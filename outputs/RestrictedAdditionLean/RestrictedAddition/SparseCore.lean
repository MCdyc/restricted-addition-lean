import RestrictedAddition.QuadDenseBlocks

namespace RA
open Grouped Pair

/-- In a minimal obstruction with four exceptional rows and no hidden
exceptional pairs there must now be at least three unused pairs. -/
structure SparseCore (n : Nat) (V : List Nat) (g : History) (h : Nat)
    : Prop extends QuadCore n V g h where
  fewTransfers : (exceptions n g).length = 4 → indirect g (exceptions n g) = 0 →
    (induced g (exceptions n g)).length ≤ 3

theorem QuadCore.toSparseCore {n h : Nat} {V : List Nat} {g : History}
    (c : QuadCore n V g h)
    (bad : unitBound V.length h + rowOverflow V g h < g.length) :
    SparseCore n V g h := by
  obtain ⟨L,p,hc⟩ := split_exceptions c.nd c.sub c.hi
  refine ⟨c,?_⟩
  intro four zero
  exact Quad.sparse_of_loss ⟨c.nd,c.hi,c.hf,p,hc,Quad.clear_zero zero,Nat.le_of_eq four⟩
    (Nat.lt_of_lt_of_le (by decide) c.large) bad

theorem sparse_witness {V : List Nat} {g : History} {h : Nat}
    (nd : V.Nodup) (hi : inside V g) (hf : fresh g) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V g h < g.length) :
    ∃ n B es j, SparseCore n B es j ∧
      es.length = unitBound B.length j + rowOverflow B es j + 1 := by
  obtain ⟨n,B,es,j,c,eq⟩ := quad_witness nd hi hf pos bad
  exact ⟨n,B,es,j,c.toSparseCore (by omega),eq⟩

/-- The remaining conjecture asks only to rule out a one-step excess. -/
def RemainingSparseCore : Prop := ∀ n V g h, SparseCore n V g h →
  g.length ≠ unitBound V.length h + rowOverflow V g h + 1

theorem uniform_iff_sparse_core : UniformSet ↔ RemainingSparseCore := by
  rw [uniform_iff_quad_core]
  constructor
  · exact fun rem n V g h c => rem n V g h c.toQuadCore
  · exact fun rem n V g h c eq => rem n V g h (c.toSparseCore (by omega)) eq

theorem positive_of_sparse_core (r : RemainingSparseCore) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_sparse_core.mpr r)

/-- A longer legal history on the original input would yield a minimal
overflow counterexample. Minimization may change the vertex set and history. -/
theorem input_sparse_core {n K : Nat} {a : State} {es : History}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ k V g h, SparseCore k V g h ∧
      g.length = unitBound V.length h + rowOverflow V g h + 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_,loss⟩ := input_four_core hl bad
  exact sparse_witness c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large) loss

end RA
