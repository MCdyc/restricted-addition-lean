import RestrictedAddition.AllocationBound
import RestrictedAddition.RemainingSCC

namespace RA
open Grouped

/-- A whole static strongly connected component and a predecessor-closed
prefix. Only one component needs to cross the capacity threshold. -/
structure CriticalBlock (n m : Nat) (es : History) (D B : List Nat) : Prop where
  nd : (D++B).Nodup
  sub : D++B ⊆ List.range n
  ne : B ≠ []
  same : ∀ x ∈ B, ∀ y ∈ B, SameComponent es x y
  maximal : ∀ x ∈ B, ∀ y, SameComponent es x y → y ∈ B
  before : ∀ x y, (x,y) ∈ es → y ∈ D → x ∈ D
  closed : ∀ x y, (x,y) ∈ es → y ∈ D++B → x ∈ D++B
  short : D.length < m-1
  crosses : m < (D++B).length

end RA
