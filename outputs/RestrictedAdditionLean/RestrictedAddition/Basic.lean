import Std

namespace RA

abbrev State := Nat → Nat
abbrev Edge := Nat × Nat
abbrev History := List Edge

def step (a : State) (e : Edge) : State :=
  fun i => if i = e.2 then a e.1 + a e.2 else a i

def run (a : State) (es : History) : State := es.foldl step a

def inside (V : List Nat) (es : History) : Prop :=
  ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2

def fresh (es : History) : Prop :=
  es.Pairwise (fun e f => e ≠ f ∧ e ≠ f.swap)

def safe (K : Nat) (a : State) : History → Prop
  | [] => True
  | e :: es => a e.1 + a e.2 ≤ K ∧ safe K (step a e) es

def Legal (V : List Nat) (K : Nat) (a : State) (es : History) : Prop :=
  inside V es ∧ fresh es ∧ safe K a es

def monoOn (n : Nat) (a : State) : Prop :=
  ∀ i j, i ≤ j → j < n → a i ≤ a j

def pref (a : State) (j : Nat) : Nat := ((List.range j).map a).sum

def cap (K : Nat) (a : State) (i : Nat) : Nat :=
  ((List.range (i+1)).filter (fun j => pref a j + a i ≤ K)).length - 1

def greedy (n K : Nat) (a : State) : Nat :=
  ((List.range n).map (cap K a)).sum

def plan (n K : Nat) (a : State) : History :=
  (List.range n).reverse.flatMap (fun i => (List.range (cap K a i)).map (fun j => (j,i)))

def unitBound (n M : Nat) : Nat :=
  ((List.range n).map (fun i => min i (M-1))).sum

end RA
