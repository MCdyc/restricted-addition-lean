import RestrictedAddition.SparseCore
import RestrictedAddition.QuadInsertion
import RestrictedAddition.FirstPair
import RestrictedAddition.LastPair

namespace RA
open Pair Grouped

variable {V R L : List Nat} {es : History} {n h a b : Nat}

namespace Quad

theorem overflow_of_insertion (pos : 0 < h)
    (three : 3 ≤ (induced es R).length) (can : ¬Saturated V es R L h) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨_,ww,more,loss⟩ := insert_loss bad can
  have := sparse_of_loss ww pos loss
  omega

theorem Saturated.no_first (s : Saturated V es R L h) (w : ClearFour V es R L)
    (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b) (ab : (a,b) ∉ es) (ba : (b,a) ∉ es) :
    ¬FirstPair V es a b := by
  intro c
  have high : rowOverflow V es h + 2 ≤ rowOverflow V ((a,b)::es) h :=
    s a ha b hb [] es rfl (first_pair_clear w ha hb ne ab ba c)
  have low := first_pair_overflow w hb c h
  omega

theorem Saturated.no_last (s : Saturated V es R L h) (w : ClearFour V es R L) :
    ¬CanAdd V es R h a b := by
  intro c
  have high : rowOverflow V es h + 2 ≤ rowOverflow V (es++[(a,b)]) h :=
    s a c.ha b c.hb es [] (by simp) (c.clear w)
  have low := c.cost w
  omega

/-- Either the first or the last position is enough to close a three-edge
case. All conditions are expressed in the original history. -/
def Endpoint (V : List Nat) (es : History) (R : List Nat) (h : Nat) : Prop :=
  ∃ a b, CanAdd V es R h a b ∨
    (a ∈ R ∧ b ∈ R ∧ a ≠ b ∧ (a,b) ∉ es ∧ (b,a) ∉ es ∧ FirstPair V es a b)

theorem overflow_endpoint (w : ClearFour V es R L) (pos : 0 < h)
    (three : 3 ≤ (induced es R).length) (can : Endpoint V es R h) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply overflow_of_insertion pos three
  intro sat
  obtain ⟨a,b,e | ⟨ha,hb,ne,ab,ba,c⟩⟩ := can
  · exact sat.no_last w e
  · exact sat.no_first w ha hb ne ab ba c

def RemainingSaturated : Prop :=
  ∀ n V g R L k, ZeroCore n V g R L k → (induced g R).length ≤ 3 →
    Saturated V g R L k → g.length ≤ unitBound V.length k + rowOverflow V g k

theorem zero_iff_saturated : ZeroStatement ↔ RemainingSaturated := by
  constructor
  · exact fun z n V g R L k c _ _ => z V g R L k c.toClearFour (by have := c.large; omega)
  · intro z V g R L k w pos
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨_,_,_,_,_,_,c,s,_,loss⟩ := saturated_witness w (labels V) pos bad
    have few := sparse_of_loss c.toClearFour (by have := c.large; omega) loss
    exact Nat.not_le_of_lt loss (z _ _ _ _ _ _ c few s)

end Quad

theorem uniform_quad_endpoint (hp : 0 < h) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n h es) (p : (R++L).Perm (List.range n)) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (four : R.length ≤ 4) (three : 3 ≤ (induced es R).length)
    (can : Quad.Endpoint (List.range n) es R h) :
    es.length ≤ unitBound n h :=
  Quad.use_rows hi hr (Quad.overflow_endpoint ⟨List.nodup_range,hi,hf,p,hc,cl,four⟩ hp three can)

/-- Separate the entire four-row zero-hidden-pair branch from the other
cores in the general greedy conjecture. -/
def RemainingOther : Prop := ∀ n V g h, QuadCore n V g h →
  ¬((exceptions n g).length = 4 ∧ indirect g (exceptions n g) = 0) →
  g.length ≠ unitBound V.length h + rowOverflow V g h + 1

theorem uniform_iff_saturated : UniformSet ↔ RemainingOther ∧ Quad.RemainingSaturated := by
  rw [Quad.zero_iff_saturated.symm]
  constructor
  · intro u
    refine ⟨fun n V g h c _ => uniform_iff_quad_core.mp u n V g h c,?_⟩
    intro V g R L h w pos
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨n,X,es,j,c,eq⟩ := quad_witness w.nd w.hi w.hf pos bad
    exact uniform_iff_quad_core.mp u n X es j c eq
  · rintro ⟨other,z⟩
    apply uniform_iff_quad_core.mpr
    intro n V g h c eq
    by_cases q : (exceptions n g).length = 4 ∧ indirect g (exceptions n g) = 0
    · obtain ⟨L,p,hc⟩ := split_exceptions c.nd c.sub c.hi
      have b := z V g (exceptions n g) L h
        ⟨c.nd,c.hi,c.hf,p,hc,Quad.clear_zero q.2,Nat.le_of_eq q.1⟩ (by have := c.large; omega)
      omega
    · exact other n V g h c q eq

theorem positive_of_saturated (r : RemainingOther) (s : Quad.RemainingSaturated) :
    PositiveGreedy :=
  positive_of_uniform (uniform_iff_saturated.mpr ⟨r,s⟩)

end RA
