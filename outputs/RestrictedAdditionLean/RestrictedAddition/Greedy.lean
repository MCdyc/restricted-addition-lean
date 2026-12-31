import RestrictedAddition.Basic

/-!
The lower bound works for any order of the starting entries. The optimality
question uses this construction with the entries in nondecreasing order.
No bound is assumed for an entry which is never used in an operation.
-/

namespace RA

theorem pref_succ (a : State) (i : Nat) :
    pref a (i + 1) = pref a i + a i := by
  simp [pref, List.range_succ, List.sum_append]

theorem pref_mono (a : State) {i j : Nat} (h : i ≤ j) : pref a i ≤ pref a j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [pref_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem cap_le (K : Nat) (a : State) (i : Nat) : cap K a i ≤ i := by
  have h := List.length_filter_le (fun j => decide (pref a j + a i ≤ K)) (List.range (i+1))
  rw [List.length_range] at h
  unfold cap
  omega

private theorem count_fits {a : State} {r j b K : Nat} (hj : j ≤ r)
    (h : pref a j + b ≤ K) :
    j + 1 ≤ ((List.range (r+1)).filter (fun t => pref a t + b ≤ K)).length := by
  induction hj with
  | refl =>
    have hf : (List.range (j+1)).filter (fun t => decide (pref a t + b ≤ K)) =
        List.range (j+1) := by
      apply List.filter_eq_self.mpr
      intro t ht
      have htj := List.mem_range.mp ht
      exact decide_eq_true (Nat.le_trans (Nat.add_le_add_right (pref_mono a (by omega : t ≤ j)) b) h)
    rw [hf, List.length_range]
    exact Nat.le_refl _
  | step hj ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem le_cap {j i K : Nat} {a : State} (hji : j ≤ i) (h : pref a j + a i ≤ K) :
    j ≤ cap K a i := by
  have h' := count_fits hji h
  unfold cap
  omega

private theorem count_too_big {a : State} {r j b K : Nat} (hj : j ≤ r)
    (h : K < pref a j + b) :
    ((List.range r).filter (fun t => pref a t + b ≤ K)).length ≤ j := by
  induction hj with
  | refl =>
    simpa using List.length_filter_le (fun t => decide (pref a t + b ≤ K)) (List.range j)
  | @step r hj ih =>
    have hn : ¬ pref a r + b ≤ K := by
      have := pref_mono a hj
      omega
    simpa [List.range_succ, List.filter_append, hn] using ih

theorem cap_fits {K : Nat} {a : State} {i : Nat} (h : 0 < cap K a i) :
    pref a (cap K a i) + a i ≤ K := by
  apply Nat.le_of_not_lt
  intro hn
  have h' := count_too_big (show cap K a i ≤ i + 1 from Nat.le.step (cap_le K a i)) hn
  unfold cap at h' h
  omega

/-- For a positive requested count, the formula for the prefix capacity is exact. -/
theorem le_cap_iff {j i K : Nat} {a : State} (hj : 0 < j) :
    j ≤ cap K a i ↔ j ≤ i ∧ pref a j + a i ≤ K := by
  constructor
  · intro h
    exact ⟨Nat.le_trans h (cap_le K a i),
      Nat.le_trans (Nat.add_le_add_right (pref_mono a h) (a i)) (cap_fits (Nat.lt_of_lt_of_le hj h))⟩
  · rintro ⟨h1,h2⟩
    exact le_cap h1 h2

theorem greedy_const_one (n K : Nat) : greedy n K (fun _ => 1) = unitBound n K := by
  unfold greedy unitBound
  congr 1
  apply List.map_congr_left
  intro i _
  have hm (j : Nat) : pref (fun _ => 1) j = j := by
    simp [pref, List.map_const', List.sum_replicate_nat]
  let a : State := fun _ => 1
  change cap K a i = min i (K-1)
  have hc := cap_le K a i
  have upper : cap K a i ≤ K-1 := by
    by_cases hp : 0 < cap K a i
    · have H := cap_fits hp
      change pref (fun _ => 1) (cap K a i) + 1 ≤ K at H
      rw [hm] at H
      omega
    · omega
  apply Nat.le_antisymm (by omega)
  by_cases hk : 0 < K
  · apply le_cap (by omega)
    change pref (fun _ => 1) (min i (K-1)) + 1 ≤ K
    rw [hm]
    omega
  · omega

/-- The transfers into one fixed target, in source order. -/
private def block (i k : Nat) : History := (List.range k).map (fun j => (j,i))

private theorem block_succ (i k : Nat) :
    block i (k+1) = block i k ++ [(k,i)] := by
  simp [block, List.range_succ]

private theorem plan_succ (n K : Nat) (a : State) :
    plan (n+1) K a = block n (cap K a n) ++ plan n K a := by
  simp [plan, block, List.range_succ]

theorem plan_length (n K : Nat) (a : State) : (plan n K a).length = greedy n K a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plan_succ, List.length_append, ih]
    simp [greedy, block, List.range_succ, List.sum_append, Nat.add_comm]

private theorem mem_block {e : Edge} {i k : Nat} (h : e ∈ block i k) :
    e.1 < k ∧ e.2 = i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hj, rfl⟩

theorem mem_plan {n K : Nat} {a : State} {e : Edge} (h : e ∈ plan n K a) :
    e.1 < e.2 ∧ e.2 < n := by
  induction n with
  | zero => simp [plan] at h
  | succ n ih =>
    rw [plan_succ] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h1, h2⟩ := mem_block h
      have := cap_le K a n
      omega
    · have := ih h
      omega

private theorem block_fresh (i k : Nat) (h : k ≤ i) : fresh (block i k) := by
  induction k with
  | zero => simp [block, fresh]
  | succ k ih =>
    rw [block_succ]
    apply List.pairwise_append.mpr
    refine ⟨ih (by omega), by simp, ?_⟩
    intro e he f hf
    obtain rfl := List.mem_singleton.mp hf
    obtain ⟨h1, h2⟩ := mem_block he
    exact ⟨fun heq => by subst e; simp at h1,
      fun heq => by subst e; simp at h2; omega⟩

theorem plan_fresh (n K : Nat) (a : State) : fresh (plan n K a) := by
  induction n with
  | zero => simp [fresh, plan]
  | succ n ih =>
    rw [plan_succ]
    apply List.pairwise_append.mpr
    refine ⟨block_fresh _ _ (cap_le K a n), ih, ?_⟩
    intro e he f hf
    have h2 := (mem_block he).2
    have h3 := mem_plan hf
    exact ⟨fun heq => by subst e; omega, fun heq => by subst e; simp at h2; omega⟩

private theorem join_safe {K : Nat} {a : State} {xs ys : History}
    (hx : safe K a xs) (hy : safe K (run a xs) ys) : safe K a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => exact hy
  | cons e xs ih =>
    rw [safe] at hx
    exact ⟨hx.1, ih hx.2 hy⟩

private theorem run_block_succ (b : State) (i k : Nat) :
    run b (block i (k+1)) = step (run b (block i k)) (k,i) := by
  rw [block_succ]
  simp [run, List.foldl_append]

private theorem block_unchanged (b : State) (i k j : Nat) (hj : j ≠ i) :
    run b (block i k) j = b j := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run_block_succ, step, hj, ih]

private theorem block_target {a b : State} {i k : Nat} (hk : k ≤ i)
    (hab : ∀ j, j ≤ i → b j = a j) :
    run b (block i k) i = pref a k + a i := by
  induction k with
  | zero => simpa [run, block, pref] using hab i (Nat.le_refl _)
  | succ k ih =>
    rw [run_block_succ]
    simp only [step, ite_true]
    rw [block_unchanged b i k k (by omega), ih (by omega), hab k (by omega), pref_succ]
    omega

private theorem block_safe {K i k : Nat} {a b : State} (hk : k ≤ cap K a i)
    (hab : ∀ j, j ≤ i → b j = a j) : safe K b (block i k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hi, hs⟩ := (le_cap_iff (by omega : 0 < k + 1)).mp hk
    rw [block_succ]
    apply join_safe (ih (by omega))
    rw [safe]
    refine ⟨?_, trivial⟩
    change run b (block i k) k + run b (block i k) i ≤ K
    rw [block_unchanged b i k k (by omega), hab k (by omega), block_target (by omega) hab]
    rw [pref_succ] at hs
    omega

/-- Before processing target n-1, all entries of index less than n are unchanged. -/
private theorem plan_safe_from {n K : Nat} {a b : State}
    (hab : ∀ j, j < n → b j = a j) : safe K b (plan n K a) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    rw [plan_succ]
    apply join_safe (block_safe (Nat.le_refl _) (fun j hj => hab j (by omega)))
    apply ih
    intro j hj
    rw [block_unchanged _ _ _ _ (by omega), hab j (by omega)]

theorem plan_legal (n K : Nat) (a : State) : Legal (List.range n) K a (plan n K a) := by
  refine ⟨?_, plan_fresh n K a, plan_safe_from (fun _ _ => rfl)⟩
  intro e he
  obtain ⟨h1, h2⟩ := mem_plan he
  exact ⟨List.mem_range.mpr (Nat.lt_trans h1 h2), List.mem_range.mpr h2, Nat.ne_of_lt h1⟩

/-- Rescaling every entry by the same positive integer preserves feasibility
when the cap is divided with integer rounding down. -/
theorem safe_divide {K d : Nat} (hd : 0 < d) (a : State) (es : History)
    (h : safe K (fun i => a i * d) es) : safe (K / d) a es := by
  induction es generalizing a with
  | nil => trivial
  | cons e es ih =>
    rw [safe] at h ⊢
    constructor
    · rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
      exact h.1
    · apply ih
      have hs : (fun i => step a e i * d) = step (fun i => a i * d) e := by
        funext i
        by_cases hi : i = e.2 <;> simp [step, hi, Nat.add_mul]
      rw [hs]
      exact h.2

theorem greedy_const_div (n K d : Nat) (hd : 0 < d) :
    greedy n K (fun _ => d) = unitBound n (K / d) := by
  rw [← greedy_const_one]
  have hc : cap K (fun _ => d) = cap (K / d) (fun _ => 1) := by
    funext i
    have hf :
        (List.range (i+1)).filter (fun j => decide (pref (fun _ => d) j + d ≤ K)) =
        (List.range (i+1)).filter (fun j => decide (pref (fun _ => 1) j + 1 ≤ K / d)) := by
      apply List.filter_congr
      intro j _
      simp [pref, List.map_const', List.sum_replicate_nat, Nat.le_div_iff_mul_le hd, Nat.add_mul]
    unfold cap
    rw [hf]
  unfold greedy
  rw [hc]

end RA
