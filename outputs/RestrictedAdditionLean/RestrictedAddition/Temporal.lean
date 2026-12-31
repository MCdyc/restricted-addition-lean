import RestrictedAddition.Basic

namespace RA

def path (x y : Nat) : History → Prop
  | [] => x = y
  | e :: es => path x y es ∨ (x = e.1 ∧ path e.2 y es)

/-- A reception at x followed by a time-respecting path to y (possibly of length zero). -/
def via (x y : Nat) : History → Prop
  | [] => False
  | e :: es => via x y es ∨ (x = e.2 ∧ path x y es)

def adj (es : History) (x y : Nat) : Prop :=
  (x,y) ∈ es ∨ (y,x) ∈ es

def block (es : History) (x v : Nat) : Prop :=
  (x,v) ∈ es ∧ ¬ path v x es ∧ ∀ z, via z x es → adj es z v

def Received (x : Nat) (es : History) : Prop :=
  ∃ e ∈ es, e.2 = x

def cut (v : Nat) (neighbors : Nat → Bool) (seen : List Nat) : History → History
  | [] => []
  | e :: es =>
    let rest := cut v neighbors (e.2 :: seen) es
    if e.1 = v ∨ e.2 = v ∨ (neighbors e.2 = false ∧ e.2 ∉ seen)
    then rest else e :: rest

def prune (v : Nat) (es : History) : History :=
  cut v (fun x => es.contains (x,v) || es.contains (v,x)) [] es

end RA
