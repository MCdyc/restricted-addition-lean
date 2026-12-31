import RestrictedAddition.PairMark

namespace RA.Pair

/-- Split the first two places from the list of greedy contributions. -/
private theorem pair_shift {L : List Nat} {t : Nat}
    (ht : 1 ≤ t) (hd : L.Nodup) :
    unitBound (L.length + 2) (t+1) =
      (L.map (fun i => min (L.idxOf i + 2) t)).sum + 1 := by
  have hidx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,hd.idxOf_getElem]
  unfold unitBound
  rw [Nat.add_comm L.length, List.range_add,List.map_append,List.sum_append,
    Nat.add_sub_cancel, ← hidx,List.map_map,List.map_map]
  have hr : List.range 2 = [0,1] := rfl
  simp [hr,Function.comp_def, Nat.add_comm 2, Nat.min_eq_left ht,Nat.add_comm 1]

/-- Separate the two possible exceptional senders from the ordinary ones. -/
private theorem degree_bound {es : History} {L : List Nat} {a b i : Nat}
    (base : Base es L a b) :
    (senders i es).length ≤
      ((senders i es).filter (fun j => decide (j ∈ L))).length + edge es a i + edge es b i := by
  let R := [a,b].filter (fun j => decide ((j,i) ∈ es))
  have sub : senders i es ⊆ ((senders i es).filter (fun j => decide (j ∈ L))) ++ R := by
    intro j hj
    have he := mem_senders.mp hj
    apply List.mem_append.mpr
    have h : j ∈ [a,b] ++ L := (base.hi _ he).1
    rcases List.mem_append.mp h with h | h
    · exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true he⟩)
    · exact .inl (List.mem_filter.mpr ⟨hj,decide_eq_true h⟩)
  have len : R.length = edge es a i + edge es b i := by
    by_cases ha : (a,i) ∈ es <;> by_cases hb : (b,i) ∈ es <;> simp [R,edge,ha,hb]
  have bound := (senders_nodup base.hf i).length_le_of_subset sub
  rwa [List.length_append,len,← Nat.add_assoc] at bound

private theorem marked_sum {L C D : List Nat} {f g : Nat → Nat}
    (h : ∀ i ∈ L, f i + (if i ∈ C then 1 else 0) + (if i ∈ D then 1 else 0) ≤ g i) :
    (L.map f).sum + (L.filter fun i => decide (i ∈ C)).length +
      (L.filter fun i => decide (i ∈ D)).length ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have h0 := h x List.mem_cons_self
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;>
      simp [hc,hd] at h0 ⊢ <;> omega

private theorem marked_le {L C : List Nat} (nd : C.Nodup) (sub : C ⊆ L) :
    C.length ≤ (L.filter fun i => decide (i ∈ C)).length := by
  exact nd.length_le_of_subset (fun _ hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)

/-- Mark each row from Y and Z independently. A row marked twice misses
    both exceptional senders and has fewer than t-1 ordinary senders. -/
theorem pair_charge_clip {es : History} {L : List Nat} {a b t : Nat}
    (base : Base es L a b) (ht : 1 ≤ t)
    (Y Z : Pred) (k : Nat) (hk : k ≤ 1)
    (ym : ∀ i ∈ L, Y i → (a,i) ∉ es ∨ (b,i) ∉ es)
    (za : NoSend L es a Z) (zb : k = 0 → NoSend L es b Z)
    (both : ∀ i ∈ L, Y i → Z i → (a,i) ∉ es ∧ (b,i) ∉ es) :
    (L.map (fun i => min (senders i es).length t)).sum +
      min (num L Y) (t-1-num L (Ext L es Y)) +
      min (num L Z) (t-k-num L (Ext L es Z)) + 1 ≤ unitBound (L.length+2) (t+1) := by
  obtain ⟨C,cn,cs,cl,cy⟩ := mark base Y (t-1)
  obtain ⟨D,dn,ds,dl,dz⟩ := mark base Z (t-k)
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).2
  rw [← cl, ← dl, pair_shift ht nd]
  apply Nat.add_le_add_right
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (marked_le cn cs) _) (marked_le dn ds)) ?_
  apply marked_sum
  intro i hi
  have g := degree_bound (i := i) base
  have u := order_predecessors nd base.ho base.hf hi (fun e => (base.hi _ e).2.2 rfl)
  have ea : edge es a i ≤ 1 := by unfold edge; split <;> omega
  have eb : edge es b i ≤ 1 := by unfold edge; split <;> omega
  by_cases hC : i ∈ C
  · obtain ⟨hy,ny⟩ := cy i hC
    by_cases hD : i ∈ D
    · obtain ⟨ha,hb⟩ := both i hi hy (dz i hD).1
      simp [edge,ha,hb] at g
      rw [ite_eq_left hC,ite_eq_left hD]
      omega
    · rw [ite_eq_left hC,ite_eq_right hD]
      rcases ym i hi hy with ha | hb
      · rw [show edge es a i = 0 by simp [edge,ha]] at g
        omega
      · rw [show edge es b i = 0 by simp [edge,hb]] at g
        omega
  · rw [ite_eq_right hC]
    by_cases hD : i ∈ D
    · rw [ite_eq_left hD]
      obtain ⟨hz,nz⟩ := dz i hD
      rw [show edge es a i = 0 by simp [edge,za i hi hz]] at g
      by_cases h : k = 0
      · rw [show edge es b i = 0 by simp [edge,zb h i hi hz]] at g
        omega
      · omega
    · rw [ite_eq_right hD]
      omega

theorem pair_charge {es : History} {L : List Nat} {a b t : Nat}
    (base : Base es L a b) (ht : 1 ≤ t) (cap : ∀ i ∈ L, (senders i es).length ≤ t)
    (Y Z : Pred) (k : Nat) (hk : k ≤ 1)
    (ym : ∀ i ∈ L, Y i → (a,i) ∉ es ∨ (b,i) ∉ es)
    (za : NoSend L es a Z) (zb : k = 0 → NoSend L es b Z)
    (both : ∀ i ∈ L, Y i → Z i → (a,i) ∉ es ∧ (b,i) ∉ es) :
    (L.map (fun i => (senders i es).length)).sum +
      min (num L Y) (t-1-num L (Ext L es Y)) +
      min (num L Z) (t-k-num L (Ext L es Z)) + 1 ≤ unitBound (L.length+2) (t+1) := by
  have h := pair_charge_clip base ht Y Z k hk ym za zb both
  have he : L.map (fun i => min (senders i es).length t) = L.map (fun i => (senders i es).length) :=
    List.map_congr_left (fun i hi => Nat.min_eq_left (cap i hi))
  rwa [he] at h

end RA.Pair

