import RestrictedAddition.UniformCheck
import RestrictedAddition.Blocks
import RestrictedAddition.Bridge

namespace RA

/-- The case left to rule out. The exact excess is one because any longer
history has a prefix of that length. -/
def Remaining : Prop :=
  ∀ (n m : Nat) (es : History),
    4 ≤ m → m + 3 ≤ n →
    inside (List.range n) es → fresh es → RowBound n m es →
    es.length = unitBound n m + 1 →
    2 ≤ (exceptions n es).length →
    (∀ V, V.Perm (List.range n) → ¬ Blocks es V) → False

theorem uniform_iff_remaining : UniformSet ↔ Remaining := by
  constructor
  · intro u n m es h _ hi hf hr len _ _
    have := u n m es (by omega) hi hf hr
    omega
  · intro rem n m es hm hi hf hr
    apply Nat.le_of_not_lt
    intro bad
    let f := es.take (unitBound n m + 1)
    have sub : f.Sublist es := List.take_sublist _ _
    have len : f.length = unitBound n m + 1 := by
      simp only [f,List.length_take]
      omega
    have i : inside (List.range n) f := fun e he => hi e (sub.subset he)
    have fresh' : fresh f := List.Pairwise.sublist sub hf
    have rows : RowBound n m f := by
      intro y hy
      obtain ⟨S,c,l⟩ := hr y hy
      exact ⟨S,fun x p => c x (pathMono sub p),l⟩
    have four : 4 ≤ m := by
      apply Nat.le_of_not_lt
      intro h
      have := small_rows_three hm (by omega) i fresh' rows
      omega
    have diff : m+3 ≤ n := by
      apply Nat.le_of_not_lt
      intro h
      have := uniform_two hm (by omega) i fresh' rows
      omega
    have two : 2 ≤ (exceptions n f).length := by
      apply Nat.le_of_not_lt
      intro h
      have := at_most_one hm i fresh' rows (by omega)
      omega
    apply rem n m f four diff i fresh' rows len two
    intro V p b
    have := uniform_blocks hm i fresh' rows p b
    omega

/-- Transfer the uniform estimate back to sorted positive-weight instances.
No assumption about the remaining conjecture is required. -/
theorem weighted_gap {n m K : Nat} {a : State} {es : History}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es) :
    es.length ≤ greedy n K a + unitBound (m-1) (m-1) := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_gap hpos hi hf (expanded_rows hm hpos hs hl)
  have := expanded_cost hm hpos hs es
  omega

/-- The exact target is always attained in the set model itself. -/
theorem uniform_attained (n m : Nat) (hm : 0 < m) :
    ∃ es, inside (List.range n) es ∧ fresh es ∧ RowBound n m es ∧
      es.length = unitBound n m := by
  let a : State := fun _ => 1
  have legal := plan_legal n m a
  refine ⟨plan n m a,legal.1,legal.2.1,?_,(plan_length n m a).trans (greedy_const_one n m)⟩
  intro y hy
  have pre (i : Nat) : pref a i = i := by
    simp [pref,a,List.map_const',List.sum_replicate_nat]
  have h : PrefixSize n m a (min m n) := by
    unfold PrefixSize
    rw [pre,pre]
    omega
  have sorted : monoOn n a := fun _ _ _ _ => Nat.le_refl _
  obtain ⟨S,c,l,_⟩ := original_support h (by omega) sorted legal hy
  exact ⟨S,c,by omega⟩

end RA
