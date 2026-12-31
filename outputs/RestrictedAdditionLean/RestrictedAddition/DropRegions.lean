import RestrictedAddition.SpireShape
import RestrictedAddition.SideRegions

namespace RA.Drop
open Pair Gate Grouped

/-- There is a D contact after the first of A's transfers and before
the second, measured by the root of the receiving cone. -/
def Hit (es : History) (L : List Nat) (a b c d : Nat) : Prop :=
  ∃ l s k r, es = l ++ (a,b)::s ∧ es = k ++ (a,c)::r ∧ l ⊆ k ∧
    ¬NoSend L es d (Tail.Between es L a l k)

/-- Information carried by B through D and its early contact with A. -/
def Carry (es : History) (a b c d : Nat) (z : Bool) (P X Y : Pred) (i : Nat) :=
  if z then X i ∨ (path i d es ∧ Outer.Arrive es a b c P i)
  else Y i ∨ path i d es

end RA.Drop
