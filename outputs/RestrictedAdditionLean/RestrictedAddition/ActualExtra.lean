import RestrictedAddition.HiddenBudget
import RestrictedAddition.HighClique
import RestrictedAddition.ActualComponent

namespace RA.Realize
open Grouped Pair

variable {V L R T : List Nat} {es : History} {h k t j : Nat}

/-- Positive precisely when an ordinary row has both sufficiently many
ordinary predecessors and at least one missing distinguished input. -/
def effective (es : History) (R : List Nat) (h i : Nat) :=
  R.length - sends es R i - room es R (h-1) i

theorem effective_eq (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L) (i : Nat) :
    effective es R h i =
      min (ordinary es L i + R.length - (h-1)) (R.length - sends es R i) := by
  obtain ⟨T,w,perm,_,_⟩ := local_setup (Nat.zero_lt_succ V.length) b.2.1 b.2.2.1
    (fun y hy => ⟨V,fun _ q => source_mem b.2.1 hy q,Nat.le_succ _⟩) b.1 p hc
  have eq := degree_parts w i
  have same : ordinary es T i = ordinary es L i := by
    unfold ordinary
    congr 1
    apply List.filter_congr
    intro x _
    simp only [perm.mem_iff]
  unfold effective room
  omega

private theorem new_extra (w : Setup es T R t) (i : Nat) :
    extra es T R t i = R.length - sends es R i - room es R t i := by
  have eq := degree_parts w i
  by_cases iv : i ∈ R++T
  · have hi := (degree_width w.nd w.hi w.hf iv).1
    have up := (width_spec w.nd w.hi iv).mpr (w.cap i iv)
    unfold extra room
    omega
  · have nil : senders i es = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun _ m => iv (w.hi _ (mem_senders.mp m)).2.1)
    have zero : deg es i = 0 := by simp [deg,nil]
    unfold extra room
    omega

/-- Quantitative exclusion of a single ordinary row, with the cost of
the remaining holes retained even in unbounded histories. -/
theorem actual_other (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (sm : R.length ≤ h) (jl : j ∈ L)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    k + ((L.erase j).map (fun i => holes es R i - blocked es R j i)).sum ≤
      ((L.erase j).map (effective es R h)).sum := by
  obtain ⟨_,T,u,w,small,_,⟨tail,rfl,ft⟩,⟨D,pm,out⟩,rm,aux,_,_,_,_,cost⟩ :=
    FourHidden.pad_preserve b.1 b.2.1 b.2.2.1 b.2.2.2.1 p hc
  have lim := room_finish w small
  rw [List.map_append,List.sum_append] at cost
  let f := es++tail
  let d := (R.map (deg f)).sum - ((T.map (room f R u)).sum + unitBound R.length R.length)
  have kd : k ≤ d := by unfold d f; omega
  have eq : (T.map (room f R u)).sum + unitBound R.length R.length + d =
      (R.map (deg f)).sum := by unfold d f; omega
  have pay := other_slots w (pm.symm.subset (List.mem_append_left D jl)) eq
  have oldin (x) (hx : x ∈ R) := ft _ (p.subset (List.mem_append_left L hx))
  have same : (L.erase j).map (extra f T R u) = (L.erase j).map (effective es R h) := by
    apply List.map_congr_left
    intro i im
    have il := List.mem_of_mem_erase im
    have se : sends f R i = sends es R i := by
      unfold sends
      congr 1
      exact List.filter_congr fun x hx => by simp [f,oldin x hx i]
    unfold effective
    rw [new_extra w,se,rm i il]
  have fees : (L.erase j).map (fun i => holes f R i - blocked f R j i) =
      (L.erase j).map (fun i => holes es R i - blocked es R j i) := by
    apply List.map_congr_left
    intro i im
    have il := List.mem_of_mem_erase im
    have no := ft i (p.subset (List.mem_append_right R il))
    have same : holes f R i = holes es R i := by
      unfold holes
      congr 1
      exact List.filter_congr fun x hx => by simp [f,oldin x hx i,no x]
    simp only [blocked,same,show (i,j) ∈ f ↔ (i,j) ∈ es by simp [f,no j]]
  have a : D.map (extra f T R u) = D.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i id
    have le := aux i (pm.symm.subset (List.mem_append_right L id)) (out i id)
    unfold extra f
    omega
  have er := pm.erase j
  rw [List.erase_append_left D jl] at er
  change d + ((T.erase j).map (fun i => holes f R i - blocked f R j i)).sum ≤
    ((T.erase j).map (extra f T R u)).sum at pay
  rw [(er.map _).sum_nat,(er.map _).sum_nat,List.map_append,List.map_append,
    List.sum_append,List.sum_append,a,same,fees,List.map_const',List.sum_replicate_nat] at pay
  omega


open CoreCut

theorem actual_another (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (sm : R.length ≤ h) (jl : j ∈ L) :
    ∃ i ∈ active es L R (h-1), i ≠ j := by
  have := b.2.2.2.2
  have k := actual_other b p hc sm jl (k:=es.length - (unitBound V.length h + rowOverflow V es h))
    (by omega)
  have nd := (List.nodup_append.mp (p.symm.nodup b.1)).2.1
  apply Classical.byContradiction
  intro no
  have zero : (L.erase j).map (effective es R h) = (L.erase j).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨ne,il⟩ := nd.mem_erase_iff.mp hi
    rw [effective_eq b p hc i]
    apply Nat.eq_zero_of_not_pos
    intro hi
    exact no ⟨i,List.mem_filter.mpr ⟨il,decide_eq_true (by constructor <;> omega)⟩,ne⟩
  rw [zero,List.map_const',List.sum_replicate_nat] at k
  omega

theorem actual_two (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (sm : R.length ≤ h) : 2 ≤ (active es L R (h-1)).length := by
  have le := p.length_eq
  rw [List.length_append] at le
  have non : L ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at le
    exact Nat.not_le_of_lt b.2.2.2.2 (overflow_two b.1 b.2.1 b.2.2.1 b.2.2.2.1 (by omega))
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ non
  obtain ⟨j,hj,_⟩ := actual_another b p hc sm hu
  obtain ⟨i,hi,ne⟩ := actual_another b p hc sm (List.mem_filter.mp hj).1
  have nd : [i,j].Nodup := by simp [ne]
  exact nd.length_le_of_subset (by simp [hi,hj])

theorem actual_one_bound (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows es L) (sm : R.length ≤ h)
    (one : (active es L R (h-1)).length ≤ 1) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  have := actual_two (V:=V) (es:=es) (h:=h) ⟨nd,hi,hf,pos,bad⟩ p hc sm
  omega

end RA.Realize
