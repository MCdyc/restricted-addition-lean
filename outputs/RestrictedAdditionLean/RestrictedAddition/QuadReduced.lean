import RestrictedAddition.QuadLoss

namespace RA
open Grouped

/-- The four-row restriction applies when all labels shared by exceptional
rows also have direct transfers. In that case at least two pairs are
unused and the six links admit no common order. -/
structure QuadCore (n : Nat) (V : List Nat) (g : History) (h : Nat)
    : Prop extends ReducedCore n V g h where
  hard : (exceptions n g).length = 4 → indirect g (exceptions n g) = 0 →
    Quad.Hard g V (exceptions n g)

theorem ReducedCore.toQuadCore {n h : Nat} {V : List Nat} {g : History}
    (c : ReducedCore n V g h)
    (bad : unitBound V.length h + rowOverflow V g h < g.length) :
    QuadCore n V g h := by
  obtain ⟨L,p,hc⟩ := split_exceptions c.nd c.sub c.hi
  refine ⟨c,?_⟩
  intro four zero
  exact Quad.hard_of_loss c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large)
    p hc (Quad.clear_zero zero) four bad

theorem quad_witness {V : List Nat} {g : History} {h : Nat}
    (nd : V.Nodup) (hi : inside V g) (hf : fresh g) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V g h < g.length) :
    ∃ n B es j, QuadCore n B es j ∧
      es.length = unitBound B.length j + rowOverflow B es j + 1 := by
  obtain ⟨n,B,es,j,c,eq⟩ := reduced_witness nd hi hf pos bad
  exact ⟨n,B,es,j,c.toQuadCore (by omega),eq⟩

/-- The remaining conjecture asks only to rule out a one-step excess. -/
def RemainingQuadCore : Prop := ∀ n V g h, QuadCore n V g h →
  g.length ≠ unitBound V.length h + rowOverflow V g h + 1

theorem uniform_iff_quad_core : UniformSet ↔ RemainingQuadCore := by
  rw [uniform_iff_reduced]
  constructor
  · exact fun rem n V g h c => rem n V g h c.toReducedCore
  · exact fun rem n V g h c eq => rem n V g h (c.toQuadCore (by omega)) eq

theorem positive_of_quad_core (r : RemainingQuadCore) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_quad_core.mpr r)

/-- A longer legal history on the original input would yield a minimal
overflow counterexample. Minimization may change the vertex set and history. -/
theorem input_quad_core {n K : Nat} {a : State} {es : History}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ k V g h, QuadCore k V g h ∧
      g.length = unitBound V.length h + rowOverflow V g h + 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_,loss⟩ := input_four_core hl bad
  exact quad_witness c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large) loss

end RA
