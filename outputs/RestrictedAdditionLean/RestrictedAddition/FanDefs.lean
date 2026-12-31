import RestrictedAddition.InnerBuild
import RestrictedAddition.OuterLast
import RestrictedAddition.SideBuild

namespace RA.Fan
open Pair Grouped Gate

structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es

end RA.Fan
