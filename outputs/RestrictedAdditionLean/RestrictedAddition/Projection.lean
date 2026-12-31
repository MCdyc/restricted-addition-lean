import RestrictedAddition.Bridge

namespace RA

/-- Replay with these weights gives the exact multiplicities at original vertices
after the auxiliary vertices have been added. -/
def projected (m K : Nat) (a : State) : State := fun i => 1 + extra m K a i

def surplus (n m K : Nat) (a : State) (es : History) : Nat :=
  ((List.range n).map (fun i => run (projected m K a) es i - m)).sum

theorem expanded_overflow {n m K : Nat} {a : State} {es : History}
    (hm : m ≤ n) (hpos : 0 < m) (hi : inside (List.range n) es) :
    overflow (List.range (n+(m-1))) m (expanded n m K a es) = surplus n m K a es := by
  let f := fun i => run (fun _ => 1) (expanded n m K a es) i - m
  have h₁ : (List.range n).map f =
      (List.range n).map (fun i => run (projected m K a) es i - m) := by
    apply List.map_congr_left
    intro i h
    have lt := List.mem_range.mp h
    unfold f
    rw [boost_value hm hpos hi i (by omega), ite_eq_left lt]
    rfl
  have h₂ : (List.range (m-1)).map (f ∘ fun j => n+j) =
      (List.range (m-1)).map (fun _ => (0:Nat)) := by
    apply List.map_congr_left
    intro j h
    have lt := List.mem_range.mp h
    simp only [Function.comp_apply, f]
    rw [boost_value hm hpos hi (n+j) (by omega), ite_eq_right (by omega), Nat.sub_self]
  change ((List.range (n+(m-1))).map f).sum = _
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, h₁, h₂]
  simp [surplus, List.map_const', List.sum_replicate_nat]

/-- Unconditional bound. It counts multiplicities, not just distinct labels. -/
theorem projection_bound {n m K : Nat} {a : State} {es : History}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hi : inside (List.range n) es) (hf : fresh es) :
    es.length ≤ greedy n K a + surplus n m K a es := by
  obtain ⟨hi',hf'⟩ := expanded_structure (K:=K) (a:=a) hm.1 hi hf
  have h := layer_bound List.nodup_range hi' hf' hpos
  rw [List.length_range, expanded_overflow hm.1 hpos hi] at h
  have e := expanded_cost hm hpos hs es
  omega

theorem projection_exact {n m K : Nat} {a : State} {es : History}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hi : inside (List.range n) es) (hf : fresh es)
    (h : ∀ i, i < n → run (projected m K a) es i ≤ m) :
    es.length ≤ greedy n K a := by
  have e := projection_bound hm hpos hs hi hf
  have hz : (List.range n).map (fun i => run (projected m K a) es i - m) =
      (List.range n).map (fun _ => (0:Nat)) :=
    List.map_congr_left fun i hi => Nat.sub_eq_zero_of_le (h i (List.mem_range.mp hi))
  simpa [surplus,hz,List.map_const', List.sum_replicate_nat] using e

/-- The scale inequality is preserved by addition. Every legal update therefore
keeps the projected target at most m. Unused entries may exceed K. -/
theorem run_scaled {n m K : Nat} {a b : State} {es : History}
    (hi : inside (List.range n) es) (hl : safe K a es)
    (hc : ∀ i, i < n → b i ≤ m)
    (hr : ∀ i, i < n → K * b i < (m+1) * a i) :
    ∀ i, i < n → run b es i ≤ m := by
  induction es generalizing a b with
  | nil => exact hc
  | cons e es ih =>
    rw [safe] at hl
    obtain ⟨h₁,h₂,_⟩ := hi e (by simp)
    have h := Nat.add_lt_add (hr _ (List.mem_range.mp h₁)) (hr _ (List.mem_range.mp h₂))
    rw [← Nat.mul_add, ← Nat.mul_add] at h
    have ht := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left (m+1) hl.1)
    rw [Nat.mul_comm (m+1) K] at ht
    have hb : b e.1 + b e.2 ≤ m := by
      apply Nat.le_of_not_lt
      intro bad
      exact Nat.not_le_of_lt ht (Nat.mul_le_mul_left K bad)
    apply ih (fun f hf => hi f (List.mem_cons_of_mem e hf)) hl.2 (b := step b e)
    · intro i hi'
      simp only [step]
      split
      · exact hb
      · exact hc i hi'
    · intro i hi'
      simp only [step]
      split
      · exact h
      · exact hr i hi'

/-- A sufficient condition for optimality, depending only on the input. -/
theorem optimal_scaled {n m K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hr : ∀ i, i < n → K * projected m K a i < (m+1) * a i) :
    Optimal n K a := by
  have hc : ∀ i, i < n → projected m K a i ≤ m := by
    intro i _
    unfold projected extra
    split <;> omega
  apply optimal_of_bound
  intro es hl
  exact projection_exact hm hpos hs hl.1 hl.2.1 (run_scaled hl.1 hl.2.2 hc hr)

end RA
