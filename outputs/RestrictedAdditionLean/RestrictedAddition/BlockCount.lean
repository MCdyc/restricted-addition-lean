import RestrictedAddition.MultiCount

namespace RA

/-- In a list without repetitions, each selected entry contributes one. -/
private theorem count_selected {L B : List Nat} (hd : L.Nodup)
    (hb : B.Nodup) (hs : B ⊆ L) :
    (L.filter (fun i => decide (i ∈ B))).length = B.length := by
  have hl : (L.filter (fun i => decide (i ∈ B))).Nodup := hd.filter _
  apply Nat.le_antisymm
  · exact hl.length_le_of_subset
      (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  · exact hb.length_le_of_subset
      (fun _ hx => List.mem_filter.mpr ⟨hs hx,decide_eq_true hx⟩)

/-- Sum the pointwise bounds, including the charge for each selected entry. -/
private theorem charged_sum {L B : List Nat} {f g : Nat → Nat}
    (hl : ∀ i ∈ L, f i + (if i ∈ B then 1 else 0) ≤ g i) :
    (L.map f).sum + (L.filter (fun i => decide (i ∈ B))).length ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := hl i List.mem_cons_self
    have rest := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    by_cases h : i ∈ B <;> simp [h] at hi ⊢ <;> omega

/-- The prefix may extend past the point where the greedy count saturates. -/
private theorem split_block {L : List Nat} (hd : L.Nodup) (r t : Nat) :
    unitBound (r + (L.length + 1)) (t+1) =
      unitBound r (t+1) + min r t +
        (L.map (fun i => min (L.idxOf i + (r+1)) t)).sum := by
  have hidx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,hd.idxOf_getElem]
  rw [show r + (L.length + 1) = (r+1) + L.length by omega]
  unfold unitBound
  rw [List.range_add,List.range_succ,List.map_append,List.map_append,
    List.sum_append,List.sum_append,← hidx,List.map_map,List.map_map]
  simp [Function.comp_def,Nat.add_comm (r+1)]

/-- Any excess of the new vertex over its greedy contribution is paid for
    by the selected entries of the following block. -/
theorem block_count {R L : List Nat} {v t : Nat} {f : Nat → Nat} {B : List Nat}
    (hd : L.Nodup) (hb : B.Nodup) (hs : B ⊆ L) (hv : f v ≤ t)
    (he : f v - R.length = B.length)
    (hl : ∀ i ∈ L, f i + (if i ∈ B then 1 else 0) ≤
      min (L.idxOf i + (R.length+1)) t)
    (hp : (R.map f).sum ≤ unitBound R.length (t+1)) :
    ((R ++ v::L).map f).sum ≤ unitBound (R ++ v::L).length (t+1) := by
  have hc := charged_sum (g := fun i => min (L.idxOf i + (R.length+1)) t) hl
  rw [count_selected hd hb hs] at hc
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.length_append,List.length_cons,split_block hd]
  omega

end RA

