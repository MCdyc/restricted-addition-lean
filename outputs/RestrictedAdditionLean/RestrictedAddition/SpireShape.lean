import RestrictedAddition.TailTargets

namespace RA.Spire

structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  cd : (c,d) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es
  bd : (b,d) ∉ es
  db : (d,b) ∉ es

end RA.Spire
