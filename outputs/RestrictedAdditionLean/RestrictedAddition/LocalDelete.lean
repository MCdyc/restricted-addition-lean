import RestrictedAddition.LocalEquiv

namespace RA.Realize
open Grouped Pair

variable {es : History} {L R X T : List Nat} {t δ i : Nat}

private theorem degree_eq_sends {V : List Nat} (nd : V.Nodup) (hi : inside V es)
    (hf : fresh es) (i : Nat) : deg es i = sends es V i := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (senders_nodup hf i) (nd.filter _)).mpr
  intro x
  simp only [List.mem_filter,mem_senders,decide_eq_true_eq]
  exact ⟨fun e => ⟨(hi _ e).1,e⟩,And.right⟩

theorem degree_parts (w : Setup es L R t) (i : Nat) :
    deg es i = sends es R i + ordinary es L i := by
  have no := (List.nodup_append.mp w.nd).2.1
  have eq : sends es L i = ordinary es L i := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (no.filter _) ((senders_nodup w.hf i).filter _)).mpr
    intro x
    simp [mem_senders,and_comm]
  rw [degree_eq_sends w.nd w.hi w.hf,← eq]
  simp [sends,List.filter_append]

private theorem keep_sends {V A : List Nat} (sub : A ⊆ V) (hi : i ∈ V) :
    sends (induced es V) A i = sends es A i := by
  unfold sends
  congr 1
  exact List.filter_congr fun j hj => by simp [induced,sub hj,hi]

private theorem degree_delete (w : Setup es L R t) (part : (X++T).Perm L)
    (hi : i ∈ R++T) :
    deg es i = deg (induced es (R++T)) i + sends es X i := by
  have all : ((R++T)++X).Perm (R++L) := by
    rw [List.append_assoc]
    exact (List.perm_append_comm.trans part).append_left _
  have dn := (List.nodup_append.mp (all.symm.nodup w.nd)).1
  have inside' := Quad.inside_induced w.hi (R++T)
  have fr : fresh (induced es (R++T)) := w.hf.sublist List.filter_sublist
  rw [degree_eq_sends w.nd w.hi w.hf,degree_eq_sends dn inside' fr,
    keep_sends (List.Subset.refl _) hi]
  unfold sends
  rw [← (all.filter _).length_eq,List.filter_append,List.length_append]

/-- Restriction keeps ordinary rows clean. Their order may be chosen
again, so the partition need not prescribe an order on T. -/
private theorem induced_local (w : Setup es L R t)
    (miniL : ∀ {g T}, Setup g T R t → T.length < L.length → Local g T R t)
    (part : (X++T).Perm L) (ne : X ≠ []) :
    Local (induced es (R++T)) T R t := by
  let g := induced es (R++T)
  have all : ((R++T)++X).Perm (R++L) := by
    rw [List.append_assoc]
    exact (List.perm_append_comm.trans part).append_left _
  have sub : R++T ⊆ R++L := fun _ e => all.subset (List.mem_append_left _ e)
  have nt := (List.nodup_append.mp (all.symm.nodup w.nd)).1
  have sl : g.Sublist es := List.filter_sublist
  have hi := Quad.inside_induced w.hi (R++T)
  have hf : fresh g := w.hf.sublist sl
  have hc : CleanRows g T := by
    intro x y hy ne reach
    have yv := List.mem_append_right R hy
    have xv := source_mem hi yv reach
    exact List.mem_filter.mpr
      ⟨w.hc _ _ (part.subset (List.mem_append_right X hy)) ne (pathMono sl reach),
        decide_eq_true ⟨xv,yv⟩⟩
  obtain ⟨U,pm,ord⟩ := direct_order hi hf (W:=T) (fun x y _ => hc x y)
    (List.nodup_append.mp nt).2.1
  have u := pm.append_left R
  have wu : Setup g U R t := by
    refine ⟨?_,hf,u.symm.nodup nt,ord,fun x y hy => hc x y (pm.subset hy),?_⟩
    · intro e he
      obtain ⟨a,b,n⟩ := hi e he
      exact ⟨u.symm.subset a,u.symm.subset b,n⟩
    · intro i hu
      obtain ⟨S,cov,sz⟩ := w.cap i (sub (u.subset hu))
      exact ⟨S,fun x p => cov x (pathMono sl p),sz⟩
  have len := part.length_eq
  rw [List.length_append] at len
  have := List.length_pos_iff.mpr ne
  have solved := miniL wu (by rw [pm.length_eq]; omega)
  unfold Local at solved
  rw [(pm.map _).sum_nat] at solved
  exact solved

/-- Deleting ordinary inputs increases the room at a surviving
ordinary row exactly up to the remaining distinguished slots. -/
theorem room_delete (w : Setup es L R t) (part : (X++T).Perm L) (hi : i ∈ T) :
    room (induced es (R++T)) R t i =
      room es R t i + min (sends es X i) (R.length - sends es R i - room es R t i) := by
  have iv := List.mem_append_right R hi
  have eq := degree_delete w part iv
  have il := List.mem_append_right R (part.subset (List.mem_append_right X hi))
  have le := (degree_width w.nd w.hi w.hf il).1
  have le' := (width_spec w.nd w.hi il).mpr (w.cap i il)
  unfold room
  rw [keep_sends (fun _ h => List.mem_append_left T h) iv]
  omega

/-- Necessary inequality for each nonempty deleted set of ordinary
rows. The second payment counts only useful transfers into surviving
ordinary rows. -/
theorem local_delete (w : Setup es L R t)
    (miniL : ∀ {g T}, Setup g T R t → T.length < L.length → Local g T R t)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ =
      (R.map (deg es)).sum)
    (part : (X++T).Perm L) (ne : X ≠ []) :
    (X.map (room es R t)).sum + δ ≤ (R.map (sends es X)).sum +
      (T.map (fun j => min (sends es X j) (R.length - sends es R j - room es R t j))).sum := by
  have solved := induced_local w miniL part ne
  let g := induced es (R++T)
  have dr : R.map (deg es) = R.map (fun i => deg g i + sends es X i) :=
    List.map_congr_left (fun i hi => degree_delete w part (List.mem_append_left _ hi))
  have rt : T.map (room g R t) = T.map (fun i => room es R t i +
      min (sends es X i) (R.length - sends es R i - room es R t i)) :=
    List.map_congr_left (fun _ hi => room_delete w part hi)
  change Local g T R t at solved
  unfold Local at solved
  rw [rt,Grouped.sum_plus] at solved
  rw [← (part.map _).sum_nat,List.map_append,List.sum_append,dr,Grouped.sum_plus] at eq
  omega

theorem local_delete_ord (w : Setup es L R t)
    (miniL : ∀ {g T}, Setup g T R t → T.length < L.length → Local g T R t)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ =
      (R.map (deg es)).sum)
    (part : (X++T).Perm L) (ne : X ≠ []) :
    (X.map (room es R t)).sum + δ ≤ (R.map (sends es X)).sum +
      (T.map (fun j => min (sends es X j) (ordinary es L j + R.length - t))).sum := by
  have same : T.map (fun j => min (sends es X j) (R.length - sends es R j - room es R t j)) =
      T.map (fun j => min (sends es X j) (ordinary es L j + R.length - t)) := by
    apply List.map_congr_left
    intro j hj
    have jv := List.mem_append_right R (part.subset (List.mem_append_right X hj))
    have le := (degree_width w.nd w.hi w.hf jv).1
    have cap := (width_spec w.nd w.hi jv).mpr (w.cap j jv)
    have parts := degree_parts w j
    have lim : sends es R j ≤ R.length := List.length_filter_le _ _
    unfold room
    omega
  rw [← same]
  exact local_delete w miniL eq part ne

private theorem no_double {V : List Nat} (hi : inside V es) (hf : fresh es)
    (i : Nat) (R : List Nat) : (R.map (sends es [i])).sum + sends es R i ≤ R.length := by
  induction R with
  | nil => simp [sends]
  | cons a R ih =>
    by_cases ia : (i,a) ∈ es
    · have ai := fresh_asymm hf (hi _ ia).2.2 ia
      simp [sends,ia,ai] at ih ⊢
      omega
    · by_cases ai : (a,i) ∈ es <;> simp [sends,ia,ai] at ih ⊢ <;> omega

private theorem singleton_count (i : Nat) (es : History) (L R T : List Nat) (t : Nat) :
    (T.map (fun j => min (sends es [i] j) (ordinary es L j + R.length - t))).sum =
      (T.filter (fun j => decide ((i,j) ∈ es ∧ t < ordinary es L j + R.length))).length := by
  induction T with
  | nil => rfl
  | cons j T ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases e : (i,j) ∈ es <;> by_cases h : t < ordinary es L j + R.length <;>
      simp [sends,e,h] <;> omega

theorem pad_targets (w : Setup es L R t)
    (miniL : ∀ {g T}, Setup g T R t → T.length < L.length → Local g T R t)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ =
      (R.map (deg es)).sum)
    (hi : i ∈ L) (padPos : 0 < pad es R t i) :
    δ ≤ ((L.erase i).filter (fun j => decide ((i,j) ∈ es ∧ t < ordinary es L j + R.length))).length := by
  have p : ([i] ++ L.erase i).Perm L := (List.perm_cons_erase hi).symm
  have b := local_delete_ord w miniL eq p (by simp)
  simp only [List.map_singleton,List.sum_singleton] at b
  rw [singleton_count] at b
  have bound := no_double w.hi w.hf i R
  unfold pad room at padPos
  unfold room at b
  omega

theorem pad_target (w : Setup es L R t)
    (miniL : ∀ {g T}, Setup g T R t → T.length < L.length → Local g T R t)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ =
      (R.map (deg es)).sum)
    (pos : 0 < δ) (hi : i ∈ L) (padPos : 0 < pad es R t i) :
    ∃ j ∈ L, (i,j) ∈ es ∧ t < ordinary es L j + R.length := by
  have b := pad_targets w miniL eq hi padPos
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (Nat.lt_of_lt_of_le pos b))
  obtain ⟨hj,e⟩ := List.mem_filter.mp hj
  exact ⟨j,List.mem_of_mem_erase hj,of_decide_eq_true e⟩

end RA.Realize
