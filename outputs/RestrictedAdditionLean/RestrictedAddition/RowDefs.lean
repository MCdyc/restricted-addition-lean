import RestrictedAddition.BridgeDefs

namespace RA.Rows

def EmptyRow (n : Nat) (es : History) (z : Nat) : Prop :=
  z < n ∧ ∀ x, (x,z) ∉ es

def Single (n : Nat) (es : History) (z x : Nat) : Prop :=
  z < n ∧ (x,z) ∈ es ∧ ∀ u, (u,z) ∈ es → u = x

def Stale (es : History) (z x t : Nat) : Prop :=
  t ≠ z ∧ t ≠ x ∧ (t,x) ∈ es ∧ path t z es

def Good (n : Nat) (es : History) : Prop :=
  inside (List.range n) es ∧ fresh es ∧ RowBound n 3 es

def Deficit (n : Nat) (es : History) : Prop :=
  (∃ u v, EmptyRow n es u ∧ EmptyRow n es v ∧ u ≠ v) ∨
  (∃ v w x, EmptyRow n es v ∧ Single n es w x) ∨
  (∃ u v w x y z, Single n es u x ∧ Single n es v y ∧ Single n es w z ∧
    u ≠ v ∧ u ≠ w ∧ v ≠ w)

end RA.Rows
