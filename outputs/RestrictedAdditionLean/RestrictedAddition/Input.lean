import RestrictedAddition.Multiples
import RestrictedAddition.Relabel
import RestrictedAddition.SmallRows

namespace RA

theorem optimal_small {n m K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hs : monoOn n a) (ht : m ≤ 3) :
    Optimal n K a := by
  by_cases h : m = 0
  · subst m
    exact zero_prefix_optimal hm hs
  have hp : 0 < m := by omega
  exact optimal_of_bound fun _ hl =>
    reduce_bound hm hp hs hl (fun _ => small_rows_three hp ht)

/-- The statement in the original order. The proposed sequence is also
given in the original coordinates. -/
def Solved (n K : Nat) (a : State) : Prop :=
  Legal (List.range n) K a (unsortedPlan n K a) ∧
  (unsortedPlan n K a).length = greedy n K (sortedValues n a) ∧
  ∀ es, Legal (List.range n) K a es → es.length ≤ (unsortedPlan n K a).length

theorem solved_of_sorted {n K : Nat} {a : State}
    (h : Optimal n K (sortedValues n a)) : Solved n K a := by
  refine ⟨unsortedPlan_legal n K a, unsortedPlan_length n K a, ?_⟩
  intro es hl
  obtain ⟨es',hl',he⟩ := (sorted_iff n K es.length a).mp ⟨es,hl,rfl⟩
  rw [unsortedPlan_length, ← he]
  exact h.2.2 es' hl'

/-- The general conjecture as stated for positive integer input. -/
def PositiveGreedy : Prop :=
  ∀ (n K : Nat) (a : State), 0 < n → 0 < K → (∀ i, i < n → 0 < a i) → Solved n K a

theorem positive_of_uniform (u : UniformSet) : PositiveGreedy := by
  intro n K a _ _ _
  exact solved_of_sorted (general_of_uniform u n K _ (sorted_mono n a))

theorem solved_small {n m K : Nat} {a : State}
    (hm : PrefixSize n K (sortedValues n a) m) (ht : m ≤ 3) : Solved n K a :=
  solved_of_sorted (optimal_small hm (sorted_mono n a) ht)

theorem solved_near_full {n K : Nat} {a : State}
    (hp : pref (sortedValues (n+1) a) n ≤ K) : Solved (n+1) K a :=
  solved_of_sorted (optimal_near_full (sorted_mono (n+1) a) hp)

theorem solved_scaled {n m K : Nat} {a : State}
    (hm : PrefixSize n K (sortedValues n a) m) (hpos : 0 < m)
    (hr : ∀ i, i < n → K * projected m K (sortedValues n a) i < (m+1) * sortedValues n a i) :
    Solved n K a :=
  solved_of_sorted (optimal_scaled hm hpos (sorted_mono n a) hr)

theorem solved_equal (n K : Nat) {d : Nat} (hd : 0 < d) :
    Solved n K (fun _ => d) :=
  solved_of_sorted (optimal_equal n K hd)

theorem solved_five {n K : Nat} (hn : n ≤ 5) (a : State) : Solved n K a := by
  obtain ⟨m,hm⟩ := exists_prefixSize n K (sortedValues n a)
  by_cases h : m ≤ 3
  · exact solved_small hm h
  have := hm.1
  cases n with
  | zero => omega
  | succ n =>
    exact solved_near_full (Nat.le_trans (pref_mono _ (show n ≤ m by omega)) hm.2.1)

end RA
