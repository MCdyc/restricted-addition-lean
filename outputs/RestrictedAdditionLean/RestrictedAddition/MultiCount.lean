import RestrictedAddition.DirectOrder
import RestrictedAddition.UniformCount

namespace RA

/-- Adding one exceptional vertex contributes once for each marked ordinary
    vertex. This is the double count needed to sum the exceptional bounds. -/
private theorem add_marked (L R : List Nat) (v : Nat) (b : Nat → Nat → Bool) :
    (L.map (fun i => ((v::R).filter (fun w => b w i)).length)).sum =
      (L.filter (fun i => b v i)).length +
        (L.map (fun i => (R.filter (fun w => b w i)).length)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases h : b v i <;> simp [h] <;> omega

private theorem exceptional_count {L R : List Nat} {f : Nat → Nat}
    (b : Nat → Nat → Bool) {r : Nat}
    (hr : ∀ v ∈ R, f v ≤ r + (L.filter (fun i => b v i)).length) :
    (R.map f).sum ≤ (R.map (fun v => min r (f v))).sum +
      (L.map (fun i => (R.filter (fun v => b v i)).length)).sum := by
  induction R with
  | nil => simp
  | cons v R ih =>
    have h := hr v List.mem_cons_self
    have rest := ih (fun w hw => hr w (List.mem_cons_of_mem _ hw))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_marked]
    omega

private theorem ordinary_count {L : List Nat} {f g a : Nat → Nat}
    (hc : ∀ i ∈ L, f i + g i ≤ a i) :
    (L.map f).sum + (L.map g).sum ≤ (L.map a).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have h := hc i List.mem_cons_self
    have rest := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Split the greedy count after r places. The first r contributions form
    a triangle, and the remaining places use the shifted indices of L. -/
private theorem shifted_total {L : List Nat} {r t : Nat}
    (h : r ≤ t+1) (hd : L.Nodup) :
    unitBound (r + L.length) (t+1) =
      unitBound r r + (L.map (fun i => min (L.idxOf i + r) t)).sum := by
  have hidx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,hd.idxOf_getElem]
  have hhead : (List.range r).map (fun i => min i t) =
      (List.range r).map (fun i => min i (r-1)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  unfold unitBound
  rw [List.range_add,List.map_append,List.sum_append,Nat.add_sub_cancel,
    hhead,← hidx,List.map_map,List.map_map]
  simp only [Function.comp_def,Nat.add_comm r]

/-- Cancel the marked terms while retaining the actual contributions of
    exceptional vertices whose count is below the common cap. -/
theorem multi_count_sharp {L R : List Nat} {f : Nat → Nat} {t : Nat}
    (h : R.length ≤ t+1) (b : Nat → Nat → Bool)
    (hc : ∀ i ∈ L, f i + (R.filter (fun v => b v i)).length ≤
      min (L.idxOf i + R.length) t)
    (hr : ∀ v ∈ R, f v ≤ (R.length-1) + (L.filter (fun i => b v i)).length)
    (hd : L.Nodup) :
    ((R ++ L).map f).sum + unitBound R.length R.length ≤
      unitBound (R.length+L.length) (t+1) +
        (R.map (fun v => min (R.length-1) (f v))).sum := by
  have he := exceptional_count b hr
  have ho := ordinary_count (g := fun i => (R.filter (fun v => b v i)).length)
    (a := fun i => min (L.idxOf i + R.length) t) hc
  rw [List.map_append,List.sum_append,shifted_total h hd]
  omega

private theorem cap_sum (R : List Nat) (f : Nat → Nat) (r : Nat) :
    (R.map (fun v => min r (f v))).sum ≤ R.length * r := by
  induction R with
  | nil => simp
  | cons v R ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The exceptional vertices cost at most one additional triangle. -/
theorem multi_count {L R : List Nat} {f : Nat → Nat} {t : Nat}
    (h : R.length ≤ t+1) (b : Nat → Nat → Bool)
    (hc : ∀ i ∈ L, f i + (R.filter (fun v => b v i)).length ≤
      min (L.idxOf i + R.length) t)
    (hr : ∀ v ∈ R, f v ≤ (R.length-1) + (L.filter (fun i => b v i)).length)
    (hd : L.Nodup) :
    ((R ++ L).map f).sum ≤
      unitBound (R.length+L.length) (t+1) + unitBound R.length R.length := by
  have hs := multi_count_sharp h b hc hr hd
  have hm := cap_sum R f (R.length-1)
  have hdiag := unitBound_identity (Nat.le_refl R.length)
  omega

end RA

