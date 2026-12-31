import RestrictedAddition.InnerBuild
import RestrictedAddition.SideBuild

namespace RA.Cross

/-- The directed path A → B → C → D, together with A → D.
Both diagonals are absent. -/
structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ad : (a,d) ∈ es
  bc : (b,c) ∈ es
  cd : (c,d) ∈ es
  ac : (a,c) ∉ es
  ca : (c,a) ∉ es
  bd : (b,d) ∉ es
  db : (d,b) ∉ es

end RA.Cross
