import RestrictedAddition.QuadBound

namespace RA.Quad

private theorem count_added_edge {V : List Nat} {a b : Nat}
    (nd : V.Nodup) (ha : a ∈ V) (hb : b ∈ V) (es : History) (W : List Nat) :
    (W.map (fun x => (Pair.induced ((a,b) :: es) (V.erase x)).length)).sum =
      (W.map (fun x => (Pair.induced es (V.erase x)).length)).sum +
        (W.filter (fun x => x != b && x != a)).length := by
  induction W with
  | nil => simp
  | cons x W ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    have agree : (a ∈ V.erase x ∧ b ∈ V.erase x) ↔ (x != b && x != a) = true := by
      simp only [nd.mem_erase_iff, ha, hb, and_true, Bool.and_eq_true, bne_iff_ne]
      grind
    simp only [Pair.induced, List.filter_cons, decide_eq_true_eq, agree]
    split
    · simp only [List.length_cons]
      omega
    · omega

/-- Each edge survives deletion of exactly the vertices other than its two endpoints. -/
theorem drop_edges {V : List Nat} {es : History} (nd : V.Nodup) (hi : inside V es) :
    (V.map (fun x => (Pair.induced es (V.erase x)).length)).sum = (V.length-2) * es.length := by
  induction es with
  | nil =>
    clear nd hi
    induction V <;> simp_all [Pair.induced]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,ne⟩ := hi (a,b) (by simp)
    have bm : b ∈ V.erase a := nd.mem_erase_iff.mpr ⟨Ne.symm ne,hb⟩
    have cnt : (V.filter (fun x => x != b && x != a)).length = V.length - 2 := by
      rw [← List.filter_filter, ← nd.erase_eq_filter a, ← (nd.erase a).erase_eq_filter b,
        List.length_erase_of_mem bm, List.length_erase_of_mem ha]
      omega
    rw [count_added_edge nd ha hb, cnt, ih (fun e he => hi e (List.mem_cons_of_mem _ he)),
      List.length_cons, Nat.mul_succ]

end RA.Quad
