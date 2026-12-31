import RestrictedAddition.TransitiveExample
import RestrictedAddition.WidthCost
import RestrictedAddition.Threshold

namespace RA
open Grouped

/-- No ambient capacity is needed. The natural number n merely bounds
the names of the vertices so that the exception list is executable. -/
structure StrongCore (n : Nat) (B : List Nat) (g : History) (h : Nat) : Prop where
  nd : B.Nodup
  sub : B ⊆ List.range n
  hi : inside B g
  hf : fresh g
  strong : ∀ x ∈ B, ∀ y ∈ B, SameComponent g x y
  large : 4 ≤ h
  far : h+3 ≤ B.length
  below : low B g (h-1) + 2 ≤ h
  above : h ≤ low B g h
  many : 3 ≤ (exceptions n g).length
  few : (exceptions n g).length < unitBound h h
  triple : (exceptions n g).length = 3 →
    ¬CompletePairs g (exceptions n g) ∧ SharpRows g (exceptions n g)

variable {n m : Nat} {es : History}

theorem strong_core_at (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m < es.length) :
    ∃ D B h, CriticalBlock n m es D B ∧
      unitBound (D++B).length m < ((D++B).map (deg es)).sum ∧
      StrongCore n B (Pair.induced es B) h ∧
      unitBound B.length h + rowOverflow B (Pair.induced es B) h <
        (Pair.induced es B).length := by
  obtain ⟨D,B,block,loss,crit⟩ := critical_loss_at (k:=0) hm hi hf hr bad
  obtain ⟨pos,big,gi,gf,v⟩ := overflow_localize hi hf hr block loss
  have nd := (List.nodup_append.mp block.nd).2.1
  have sub : B ⊆ List.range n := fun _ hb => block.sub (List.mem_append.mpr (.inr hb))
  obtain ⟨h,p,l,wrong,below,above⟩ := best_threshold (by omega) big v nd gi gf
  have far : h+3 ≤ B.length := Nat.le_of_not_lt fun small =>
    Nat.not_le_of_lt wrong (overflow_two nd gi gf p (by omega))
  have many := crit.many
  have few : (exceptions n (Pair.induced es B)).length < unitBound h h := by
    have := overflow_exception_cap nd sub gi gf p
    have := unitBound_identity (Nat.le_of_lt l)
    omega
  have large : 4 ≤ h := by
    apply Nat.le_of_not_lt
    intro small
    have le := tri_le_tri (a:=h) (b:=3) (by omega)
    rw [show unitBound 3 3 = 3 from rfl] at le
    omega
  refine ⟨D,B,h,block,loss,⟨nd,sub,gi,gf,critical_strong block,large,far,below,above,
    many,few,?_⟩,wrong⟩
  intro three
  have cap : 3 < m := Nat.lt_of_not_ge fun sm =>
    Nat.not_le_of_lt bad (small_rows_three hm sm hi hf hr)
  exact ⟨crit.incomplete three,crit.tight (by omega) (by rw [three]; decide)⟩

theorem strong_core_of_violation (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m < es.length) :
    ∃ D B h, CriticalBlock n m es D B ∧
      StrongCore n B (Pair.induced es B) h ∧
      unitBound B.length h + rowOverflow B (Pair.induced es B) h <
        (Pair.induced es B).length := by
  obtain ⟨D,B,h,b,_,c,wrong⟩ := strong_core_at hm hi hf hr bad
  exact ⟨D,B,h,b,c,wrong⟩

/-- This is an open proposition. It only concerns a single strongly
connected graph, tested at a threshold with at least two rows of that size. -/
def RemainingThree : Prop :=
  ∀ n B g h, StrongCore n B g h →
    g.length ≤ unitBound B.length h + rowOverflow B g h

theorem uniform_iff_remaining_three : UniformSet ↔ RemainingThree := by
  constructor
  · intro u n B g h c
    exact overflow_of_uniform u c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large)
  · intro rem n m g hm hi hf hr
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨_,B,h,_,c,wrong⟩ := strong_core_of_violation hm hi hf hr bad
    exact Nat.not_le_of_lt wrong (rem n B _ h c)

theorem positive_of_remaining_three (r : RemainingThree) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_remaining_three.mpr r)

/-- A better legal plan in the original order would yield a violation
of the single-component inequality in the expanded history. -/
theorem input_strong_core {K : Nat} {a : State}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ fs m D B h, Legal (List.range n) K (sortedValues n a) fs ∧ fs.length = es.length ∧
      Obstruction n m K (sortedValues n a) fs ∧
      let g := expanded n m K (sortedValues n a) fs
      CriticalBlock (n+(m-1)) m g D B ∧
      StrongCore (n+(m-1)) B (Pair.induced g B) h ∧
      unitBound B.length h + rowOverflow B (Pair.induced g B) h <
        (Pair.induced g B).length := by
  obtain ⟨fs,m,hf,len,o⟩ := input_counterexample hl bad
  have := o.large_prefix
  obtain ⟨D,B,h,b,c,wrong⟩ := strong_core_of_violation (by omega) o.in_range
    o.unique_pairs o.small_support o.violates_uniform
  exact ⟨fs,m,D,B,h,hf,len,o,b,c,wrong⟩

end RA
