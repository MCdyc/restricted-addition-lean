import RestrictedAddition.BoostCount
import RestrictedAddition.BoostPaths
import RestrictedAddition.BoostValue
import RestrictedAddition.Support
import RestrictedAddition.Equal
import RestrictedAddition.NearFull

namespace RA

/-- The proposed schedule attains G, and no legal schedule beats G. -/
def Optimal (n K : Nat) (a : State) : Prop :=
  Legal (List.range n) K a (plan n K a) ∧
  (plan n K a).length = greedy n K a ∧
  ∀ es, Legal (List.range n) K a es → es.length ≤ greedy n K a

theorem optimal_of_bound {n K : Nat} {a : State}
    (h : ∀ es, Legal (List.range n) K a es → es.length ≤ greedy n K a) :
    Optimal n K a :=
  ⟨plan_legal n K a, plan_length n K a, h⟩

theorem optimal_equal (n K : Nat) {d : Nat} (hd : 0 < d) :
    Optimal n K (fun _ => d) :=
  optimal_of_bound fun _ hl => equal_bound hd hl

theorem optimal_near_full {n K : Nat} {a : State}
    (hs : monoOn (n+1) a) (hp : pref a n ≤ K) : Optimal (n+1) K a :=
  optimal_of_bound fun _ hl => near_full_bound hs hp hl

theorem exists_prefixSize (n K : Nat) (a : State) : ∃ m, PrefixSize n K a m := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, by simp [pref], .inl rfl⟩
  | succ n ih =>
    by_cases h : pref a (n+1) ≤ K
    · exact ⟨n+1, Nat.le_refl _, h, .inl rfl⟩
    obtain ⟨m, hmn, hp, he⟩ := ih
    refine ⟨m, by omega, hp, .inr ?_⟩
    rcases he with rfl | he
    · omega
    · exact he

theorem zero_prefix_optimal {n K : Nat} {a : State}
    (hm : PrefixSize n K a 0) (hs : monoOn n a) : Optimal n K a := by
  apply optimal_of_bound
  intro es hl
  cases es with
  | nil => exact Nat.zero_le _
  | cons e es =>
    have he := List.mem_range.mp (hl.1 e (by simp)).1
    have h := hs 0 e.1 (Nat.zero_le _) he
    have b : a e.1 + a e.2 ≤ K := hl.2.2.1
    have t : K < pref a (0+1) := hm.2.2.resolve_left (by omega)
    rw [pref_succ] at t
    have : pref a 0 = 0 := by simp [pref]
    omega

/-- All helper labels that reach an original vertex are in a common prefix. -/
theorem expanded_rows {n m K : Nat} {a : State} {es : History}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es) :
    RowBound (n+(m-1)) m (expanded n m K a es) := by
  intro y _
  by_cases h : y < n
  · obtain ⟨S, hc, hlen, compact⟩ := original_support hm hpos hs hl h
    refine ⟨S ++ (List.range (m-S.length)).map (fun j => n+j), ?_, ?_⟩
    · intro x p
      rcases expanded_paths hm.1 hl.1 h p with p' | ⟨z,j,_,p',hj,rfl⟩
      · exact List.mem_append.mpr (.inl (hc x p'))
      · have := compact z (hc z p')
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))
    · simp only [List.length_append, List.length_map, List.length_range]
      omega
  · refine ⟨y :: List.range (m-1), ?_, ?_⟩
    · intro x p
      simpa only [List.mem_cons, List.mem_range] using expanded_aux hm.1 hl.1 (by omega) p
    · simp only [List.length_cons, List.length_range]
      omega

def UniformAt (N m : Nat) : Prop :=
  ∀ es, inside (List.range N) es → fresh es → RowBound N m es → es.length ≤ unitBound N m

theorem reduce_bound {n m K : Nat} {a : State} {es : History}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es) (u : UniformAt (n+(m-1)) m) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have h := u _ hi hf (expanded_rows hm hpos hs hl)
  have e := expanded_cost hm hpos hs es
  omega

def GeneralGreedy : Prop := ∀ n K a, monoOn n a → Optimal n K a

/-- Conditional reduction. UniformSet is an argument, not an axiom. -/
theorem general_of_uniform (u : UniformSet) : GeneralGreedy := by
  intro n K a hs
  obtain ⟨m,hm⟩ := exists_prefixSize n K a
  by_cases h : m = 0
  · subst m
    exact zero_prefix_optimal hm hs
  have hp : 0 < m := by omega
  exact optimal_of_bound fun _ hl => reduce_bound hm hp hs hl (fun es => u _ _ es hp)

end RA
