import RestrictedAddition.GateLink
import RestrictedAddition.GatePass

namespace RA.Gate
open Pair Grouped

abbrev Root (es : History) (L : List Nat) (v p : Nat) :=
  Area es L v (fun j => j = p)

def Soft (es : History) (L : List Nat) (a b : Nat) : Prop :=
  ∃ l, Link es L a b l ∧
    ((∀ p ∈ L, ¬Parents l a p) ∨
      ∃ x ∈ L, Zone es L b x ∧ (a,x) ∈ es ∧ Cargo es L a (Parents l a) (Knows es x))

structure Pivot (es : History) (L : List Nat) (a b c : Nat) : Prop where
  ab : Points es L a b
  bc : Points es L b c
  ca : Soft es L c a
  witness : ∃ l : History, Link es L a b l ∧ Miss es L a c l ∧
    (Cargo es L a (Parents l a) (Knows es b) ∨
       ∃ p, NoSend L es c (Root es L b p) ∧
         ∃ x ∈ L, Root es L b p x ∧ Cargo es L a (Parents l a) (Knows es x))

def Clear (es : History) (R : List Nat) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → path x y es → (x,y) ∈ es

def Hit (es : History) (L : List Nat) (a b p : Nat) : Prop :=
  p ∈ L ∧ ∃ x ∈ L, Root es L b p x ∧ (a,x) ∈ es

def Event (es : History) (L R : List Nat) (e : Edge) : Prop :=
  ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ e.2 = b ∧
    (e.1 = a ∨ ((a,b) ∉ es ∧ (b,a) ∉ es ∧ Hit es L a b e.1))

def EventFree (es : History) (L R : List Nat) (s : History) :=
  ∀ e ∈ s, ¬Event es L R e

end RA.Gate
