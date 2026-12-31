import RestrictedAddition.SideDefs

namespace RA.Basin

/-- The region reached by a virtual transfer. -/
inductive Target where
  | first | middle | last
  deriving DecidableEq, Repr

/-- A true flag means the transfer into the sink is first.
In that order the first two regions precede the other transfer. -/
def early (f : Bool) (j : Target) : Bool :=
  j == .first || (f && j == .middle)

end RA.Basin
