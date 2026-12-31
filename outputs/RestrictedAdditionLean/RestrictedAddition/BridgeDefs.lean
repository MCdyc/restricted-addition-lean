import RestrictedAddition.Pivot
import RestrictedAddition.Forward

namespace RA

/-- First m weights fit, but no longer prefix within the input fits. -/
def PrefixSize (n K : Nat) (a : State) (m : Nat) : Prop :=
  m ≤ n ∧ pref a m ≤ K ∧ (m = n ∨ K < pref a (m+1))

def extra (m K : Nat) (a : State) (i : Nat) : Nat :=
  if i < m then 0 else m - 1 - cap K a i

def boost (n m K : Nat) (a : State) : History :=
  (List.range n).flatMap fun i =>
    (List.range (extra m K a i)).map fun j => (n+j,i)

def flood (n m : Nat) : History :=
  (List.range (m-1)).flatMap fun j =>
    (List.range (m-1)).map fun i => (i,n+j)

def expanded (n m K : Nat) (a : State) (es : History) : History :=
  boost n m K a ++ flood n m ++ es

def Covers (es : History) (y : Nat) (S : List Nat) : Prop :=
  ∀ x, path x y es → x ∈ S

def RowBound (n m : Nat) (es : History) : Prop :=
  ∀ y, y < n → ∃ S : List Nat, Covers es y S ∧ S.length ≤ m

/-- The uniform set conjecture, stated as an explicit premise. -/
def UniformSet : Prop :=
  ∀ (n m : Nat) (es : History), 0 < m →
    inside (List.range n) es → fresh es → RowBound n m es → es.length ≤ unitBound n m

end RA
