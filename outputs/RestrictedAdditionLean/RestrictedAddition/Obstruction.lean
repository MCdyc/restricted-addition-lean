import RestrictedAddition.Certificate

namespace RA

/-- The constraints below all hold for the *same* alleged counterexample.
They require no conjectural premise. -/
structure Obstruction (n m K : Nat) (a : State) (es : History) : Prop where
  prefix_size : PrefixSize n K a m
  large_prefix : 4 ≤ m
  outside : m + 2 ≤ n
  cyclic : ¬ ReverseTopo n es
  bad_scale : ∃ i, i < n ∧ (m+1) * a i ≤ K * projected m K a i
  excess : 0 < surplus n m K a es
  in_range : inside (List.range (n + (m-1))) (expanded n m K a es)
  unique_pairs : fresh (expanded n m K a es)
  small_support : RowBound (n + (m-1)) m (expanded n m K a es)
  violates_uniform : unitBound (n + (m-1)) m < (expanded n m K a es).length

theorem counterexample_lifts {n K : Nat} {a : State} {es : History}
    (hs : monoOn n a) (hl : Legal (List.range n) K a es)
    (bad : greedy n K a < es.length) :
    ∃ m, Obstruction n m K a es := by
  obtain ⟨m,hm⟩ := exists_prefixSize n K a
  have small : ¬ Optimal n K a := fun h => Nat.not_le_of_lt bad (h.2.2 es hl)
  have hm4 : 4 ≤ m := Nat.le_of_not_lt fun h => small (optimal_small hm hs (by omega))
  have hp : 0 < m := by omega
  have out : m + 2 ≤ n := by
    apply Nat.le_of_not_lt
    intro h
    have := hm.1
    cases n with
    | zero => omega
    | succ n =>
      exact small (optimal_near_full hs
        (Nat.le_trans (pref_mono _ (show n ≤ m by omega)) hm.2.1))
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  refine ⟨m,hm,hm4,out,fun d => Nat.not_le_of_lt bad (dag_bound hs hl d),
    ?_,?_,hi,hf,expanded_rows hm hp hs hl,?_⟩
  · apply Classical.byContradiction
    intro h
    apply small
    apply optimal_scaled hm hp hs
    intro i hi'
    exact Nat.lt_of_not_ge fun b => h ⟨i,hi',b⟩
  · have := projection_bound hm hp hs hl.1 hl.2.1
    omega
  · have := expanded_cost hm hp hs es
    omega

/-- The same reduction applied to a history in the input's original order. -/
theorem input_counterexample {n K : Nat} {a : State} {es : History}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ fs m, Legal (List.range n) K (sortedValues n a) fs ∧
      fs.length = es.length ∧ Obstruction n m K (sortedValues n a) fs := by
  obtain ⟨fs,hf,h⟩ := (sorted_iff n K es.length a).mp ⟨es,hl,rfl⟩
  rw [unsortedPlan_length, ← h] at bad
  obtain ⟨m,obs⟩ := counterexample_lifts (sorted_mono n a) hf bad
  exact ⟨fs,m,hf,h,obs⟩

end RA
