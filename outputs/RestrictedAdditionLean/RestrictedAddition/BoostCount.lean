import RestrictedAddition.BridgeDefs

/-!
Bookkeeping for the reduction to the uniform set bound. All labels are
zero-based. The auxiliary labels are n, ..., n + (m-1) - 1.
-/

namespace RA

private theorem slot_cost {n m K : Nat} {a : State} (hm : PrefixSize n K a m)
    (hs : monoOn n a) {i : Nat} (hi : i < n) :
    extra m K a i + cap K a i = min i (m-1) := by
  rcases hm with ⟨_, hfit, hmax⟩
  unfold extra
  split
  · rename_i him
    have hl := pref_mono a (show i + 1 ≤ m by omega)
    rw [pref_succ] at hl
    have h₁ := le_cap (Nat.le_refl i) (Nat.le_trans hl hfit)
    have h₂ := cap_le K a i
    omega
  · rename_i him
    have hmax' : K < pref a (m+1) := by rcases hmax with h|h <;> omega
    rw [pref_succ] at hmax'
    have hmi := hs m i (by omega) hi
    have hc : cap K a i ≤ m-1 := by
      apply Nat.le_of_not_lt
      intro h
      have h₁ := cap_fits (show 0 < cap K a i by omega)
      have h₂ := pref_mono a (show m ≤ cap K a i by omega)
      omega
    omega

private theorem boost_cost {n m K : Nat} {a : State} (hm : PrefixSize n K a m)
    (hs : monoOn n a) :
    (boost n m K a).length + greedy n K a = unitBound n m := by
  have h (l : List Nat) (hl : ∀ i ∈ l, i < n) :
      (l.map (extra m K a)).sum + (l.map (cap K a)).sum =
      (l.map (fun i => min i (m-1))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := slot_cost hm hs (hl i (by simp))
      have hr := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons, List.sum_cons]
      omega
  simpa only [boost, List.length_flatMap, List.length_map, List.length_range, greedy, unitBound]
    using h (List.range n) (fun _ hi => List.mem_range.mp hi)

private theorem flood_cost {n m : Nat} (hm : m-1 < n) :
    (flood n m).length + unitBound n m = unitBound (n + (m-1)) m := by
  have h : (fun i : Nat => min (n+i) (m-1)) = fun _ => m-1 := by
    funext i
    omega
  unfold unitBound
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def, h, flood, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate_nat, Nat.add_comm]

theorem expanded_cost {n m K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a) (es : History) :
    (expanded n m K a es).length + greedy n K a =
      unitBound (n + (m-1)) m + es.length := by
  have h₁ := boost_cost hm hs
  have h₂ := flood_cost (show m-1 < n by have := hm.1; omega)
  simp only [expanded, List.length_append]
  omega

private theorem boost_range {n m K : Nat} {a : State} {e : Edge}
    (he : e ∈ boost n m K a) :
    n ≤ e.1 ∧ e.1 < n + (m-1) ∧ m ≤ e.2 ∧ e.2 < n := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have h₁ := List.mem_range.mp hi
  have h₂ := List.mem_range.mp hj
  unfold extra at h₂
  simp only
  split at h₂ <;> omega

private theorem flood_range {n m : Nat} {e : Edge}
    (he : e ∈ flood n m) :
    e.1 < m-1 ∧ n ≤ e.2 ∧ e.2 < n + (m-1) := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have h₁ := List.mem_range.mp hi
  have h₂ := List.mem_range.mp hj
  simp only
  omega

private theorem boost_fresh (n m K : Nat) (a : State) : fresh (boost n m K a) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    have := List.mem_range.mp hi
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro j j' hj
    simp <;> omega
  · apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i i' _ hi' hii' e he f hf
    have := List.mem_range.mp hi'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hf
    simp <;> omega

private theorem flood_fresh {n m : Nat} (hm : m ≤ n) : fresh (flood n m) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i i' hi _ hii'
    have := List.mem_range.mp hi
    simp <;> omega
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro j j' hjj' e he f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    obtain ⟨i', _, rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hi
    simp <;> omega

/-- The auxiliary phases use disjoint classes of unordered pairs.
Boosts target a label at least m, whereas the flood uses sources below m-1.
Neither phase uses a pair of two original labels. -/
theorem expanded_structure {n m K : Nat} {a : State} {es : History}
    (hm : m ≤ n) (hi : inside (List.range n) es) (hf : fresh es) :
    inside (List.range (n + (m-1))) (expanded n m K a es) ∧
      fresh (expanded n m K a es) := by
  constructor
  · intro e he
    simp only [expanded, List.mem_append] at he
    simp only [List.mem_range]
    rcases he with (he | he) | he
    · have := boost_range he
      omega
    · have := flood_range he
      omega
    · have := hi _ he
      simp only [List.mem_range] at this
      omega
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨boost_fresh _ _ _ _, flood_fresh hm, ?_⟩, hf, ?_⟩
    · intro e he f hf'
      have h₁ := boost_range he
      have h₂ := flood_range hf'
      constructor
      · intro h; subst e; omega
      · intro h; subst e; simp only [Prod.fst_swap, Prod.snd_swap] at h₁; omega
    · intro e he f hf'
      have h₁ := hi _ hf'
      simp only [List.mem_range] at h₁
      have h₂ : n ≤ e.1 ∨ n ≤ e.2 := by
        rcases List.mem_append.mp he with hb | hd
        · exact Or.inl (boost_range hb).1
        · exact Or.inr (flood_range hd).2.1
      constructor
      · intro h; subst e; omega
      · intro h; subst e; simp only [Prod.fst_swap, Prod.snd_swap] at h₂; omega

end RA
