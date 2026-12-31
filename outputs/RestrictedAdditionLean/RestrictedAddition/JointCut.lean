import RestrictedAddition.LocalMinimum
import RestrictedAddition.LocalDelete

namespace RA.Realize
open Grouped Pair

/-- Minimality in the number of distinguished rows alone.
We deliberately place no minimality condition on the ordinary rows. -/
structure CoreCut (es : History) (L R : List Nat) (t δ : Nat) : Prop where
  setup : Setup es L R t
  small : R.length ≤ t+1
  pos : 0 < δ
  eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum
  mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length → Local g T W j

theorem Critical.toCut {L R : List Nat} {es : History} {t δ : Nat}
    (c : Critical es L R t δ) : CoreCut es L R t δ := ⟨c.setup,c.small,c.pos,c.eq,c.mini⟩

end RA.Realize

namespace RA.Realize.CoreCut
open Grouped Pair

variable {es : History} {R L A B X Y : List Nat} {t δ i : Nat}

def spare (es : History) (A : List Nat) (t i : Nat) :=
  A.length - sends es A i - room es A t i

private theorem combine (p : (A++B).Perm R) (q : (X++Y).Perm L) :
    ((A++Y)++(B++X)).Perm (R++L) := by
  apply List.Perm.trans _ (p.append q)
  rw [List.append_assoc,List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc B X Y]
  exact List.perm_append_comm

private theorem degree_eq_sends {V : List Nat} (nd : V.Nodup) (hi : inside V es)
    (hf : fresh es) (i : Nat) : deg es i = sends es V i := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (senders_nodup hf i) (nd.filter _)).mpr
  intro x
  simp only [List.mem_filter,mem_senders,decide_eq_true_eq]
  exact ⟨fun e => ⟨(hi _ e).1,e⟩,And.right⟩

private theorem keep_sends {V A : List Nat} (sub : A ⊆ V) (hi : i ∈ V) :
    sends (induced es V) A i = sends es A i := by
  unfold sends
  congr 1
  exact List.filter_congr fun j hj => by simp [induced,sub hj,hi]


private theorem degrees (c : CoreCut es L R t δ) (p : (A++B).Perm R) (q : (X++Y).Perm L)
    (hi : i ∈ A++Y) :
    deg es i = deg (induced es (A++Y)) i + sends es (B++X) i := by
  have all := combine p q
  have dn := (List.nodup_append.mp (all.symm.nodup c.setup.nd)).1
  have inside' := Quad.inside_induced c.setup.hi (A++Y)
  have fr : fresh (induced es (A++Y)) := c.setup.hf.sublist List.filter_sublist
  rw [degree_eq_sends c.setup.nd c.setup.hi c.setup.hf,degree_eq_sends dn inside' fr,
    keep_sends (List.Subset.refl _) hi]
  unfold sends
  rw [← (all.filter _).length_eq,List.filter_append,List.length_append]

private theorem recompute (c : CoreCut es L R t δ) (p : (A++B).Perm R) (q : (X++Y).Perm L)
    (hi : i ∈ Y) :
    room (induced es (A++Y)) A t i = room es A t i +
      min (sends es (B++X) i) (spare es A t i) := by
  have iv := List.mem_append_right A hi
  have eq := degrees c p q iv
  have il := List.mem_append_right R (q.subset (List.mem_append_right X hi))
  have le := (degree_width c.setup.nd c.setup.hi c.setup.hf il).1
  have lim := (width_spec c.setup.nd c.setup.hi il).mpr (c.setup.cap i il)
  unfold spare room
  rw [keep_sends (fun _ h => List.mem_append_left Y h) iv]
  omega

private theorem restrict (c : CoreCut es L R t δ) (p : (A++B).Perm R) (q : (X++Y).Perm L)
    (right : B ≠ []) : Local (induced es (A++Y)) Y A t := by
  let g := induced es (A++Y)
  have all := combine p q
  have sub : A++Y ⊆ R++L := fun _ e => all.subset (List.mem_append_left _ e)
  have nt := (List.nodup_append.mp (all.symm.nodup c.setup.nd)).1
  have sl : g.Sublist es := List.filter_sublist
  have hi := Quad.inside_induced c.setup.hi (A++Y)
  have hf : fresh g := c.setup.hf.sublist sl
  have hc : CleanRows g Y := by
    intro x y hy ne reach
    have yv := List.mem_append_right A hy
    have xv := source_mem hi yv reach
    exact List.mem_filter.mpr
      ⟨c.setup.hc _ _ (q.subset (List.mem_append_right X hy)) ne (pathMono sl reach),
        decide_eq_true ⟨xv,yv⟩⟩
  obtain ⟨U,pm,ord⟩ := direct_order hi hf (W:=Y) (fun x y _ => hc x y)
    (List.nodup_append.mp nt).2.1
  have u := pm.append_left A
  have wu : Setup g U A t := by
    refine ⟨?_,hf,u.symm.nodup nt,ord,fun x y hy => hc x y (pm.subset hy),?_⟩
    · intro e he
      obtain ⟨a,b,n⟩ := hi e he
      exact ⟨u.symm.subset a,u.symm.subset b,n⟩
    · intro i hu
      obtain ⟨S,cov,sz⟩ := c.setup.cap i (sub (u.subset hu))
      exact ⟨S,fun x p => cov x (pathMono sl p),sz⟩
  have len := p.length_eq
  rw [List.length_append] at len
  have := List.length_pos_iff.mpr right
  have := c.small
  have solved := c.mini wu (by omega) (by omega)
  unfold Local at solved
  rw [(pm.map _).sum_nat] at solved
  exact solved

/-- Cut both classes simultaneously. Hidden labels are charged in
the direction opposite to the incoming edges. -/
theorem joint_cut (c : CoreCut es L R t δ) (p : (A++B).Perm R) (q : (X++Y).Perm L)
    (left : A ≠ []) (right : B ≠ []) :
    δ + (B.map (unseen es A)).sum + (X.map (room es A t)).sum ≤
      (A.map (sends es (B++X))).sum +
      (Y.map (fun i => min (sends es (B++X) i) (spare es A t i))).sum := by
  have low := subset_lower c.setup c.small c.mini (Nat.le_of_eq c.eq) p (List.length_pos_iff.mpr left)
  have high := restrict c p q right
  let g := induced es (A++Y)
  have dr : A.map (deg es) = A.map (fun i => deg g i + sends es (B++X) i) :=
    List.map_congr_left (fun i hi => degrees c p q (List.mem_append_left _ hi))
  have rt : Y.map (room g A t) = Y.map (fun i => room es A t i +
      min (sends es (B++X) i) (spare es A t i)) :=
    List.map_congr_left (fun _ hi => recompute c p q hi)
  change Local g Y A t at high
  unfold Local at high
  rw [rt,Grouped.sum_plus] at high
  rw [← (q.map _).sum_nat,List.map_append,List.sum_append,dr,Grouped.sum_plus] at low
  omega

end RA.Realize.CoreCut
