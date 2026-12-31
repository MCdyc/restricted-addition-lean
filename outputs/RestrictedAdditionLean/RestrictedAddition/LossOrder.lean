import RestrictedAddition.Direct

namespace RA

private theorem sum_with_strict {L : List Nat} {f g : Nat → Nat}
    (hf : ∀ i ∈ L, f i ≤ g i) :
    (L.map f).sum + (L.filter (fun i => f i < g i)).length ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have a := hf i List.mem_cons_self
    have b := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    by_cases h : f i < g i <;> simp [h] <;> omega

/-- The bound at position j (starting at zero) is min (j+1) t.
Each distinct witness in B saves at least one unit from that bound. -/
theorem ordered_loss {L : List Nat} {t d : Nat} {f : Nat → Nat}
    (hd : L.Nodup) (hf : ∀ i ∈ L, f i ≤ min (L.idxOf i + 1) t)
    (hex : ∃ B : List Nat, B.Nodup ∧ B ⊆ L ∧ d ≤ B.length ∧
      ∀ i ∈ B, f i < t ∧ f i ≤ L.idxOf i) :
    (L.map f).sum + d ≤ unitBound (L.length + 1) (t + 1) := by
  obtain ⟨B, hb, hsub, hlen, hstrict⟩ := hex
  let g := fun i => min (L.idxOf i + 1) t
  have hs : B ⊆ L.filter (fun i => f i < g i) := by
    intro i hi
    have := hstrict i hi
    refine List.mem_filter.mpr ⟨hsub hi, decide_eq_true ?_⟩
    unfold g
    omega
  have hidx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map, List.getElem_range, hd.idxOf_getElem]
  have hsum : unitBound (L.length + 1) (t + 1) = (L.map g).sum := by
    unfold unitBound
    rw [List.range_succ_eq_map, ← hidx]
    simp [Function.comp_def, g]
  rw [hsum]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hlen (hb.length_le_of_subset hs)) _)
    (sum_with_strict (g := g) hf)

end RA
