import RestrictedAddition.CompleteThree

namespace RA.Gate
open Pair Grouped

abbrev Zone (es : History) (L : List Nat) (a : Nat) := Area es L a (fun _ => True)

/-- Early input p to a can carry any ordinary label that reached it
before sending. Predicates may be restricted to arbitrary subfamilies. -/
def Cargo (es : History) (L : List Nat) (a : Nat) (I F : Pred) : Prop :=
  ∀ p ∈ L, I p → ∀ u v : History, es = u ++ (p,a)::v →
    ∀ i ∈ L, path i p u → F i

def Miss (es : History) (L : List Nat) (a b : Nat) (l : History) : Prop :=
  NoSend L es b (Area es L a (fun p => (p,a) ∉ l))

/-- l is an initial segment. Before this cut ordinary inputs to a
also reach b or a fixed ordinary row in the predecessor cone of b. -/
structure Link (es : History) (L : List Nat) (a b : Nat) (l : History) : Prop where
  pre : List.IsPrefix l es
  rev : (b,a) ∉ es
  late : ¬path b a es → Miss es L a b l
  pass : Cargo es L a (Parents l a) (Knows es b) ∨
    ∃ x ∈ L, Zone es L b x ∧ Cargo es L a (Parents l a) (Knows es x)

def Points (es : History) (L : List Nat) (a b : Nat) := ∃ l, Link es L a b l

end RA.Gate
