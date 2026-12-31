import RestrictedAddition.GateDefs

namespace RA.Gate
open Pair Grouped

abbrev Early (es : History) (L : List Nat) (a : Nat) (l : History) :=
  Area es L a (Parents l a)
abbrev Late (es : History) (L : List Nat) (a : Nat) (l : History) :=
  Area es L a (fun p => (p,a) ∉ l)

def ToC (es : History) (L : List Nat) (c i : Nat) : Prop :=
  path i c es ∨ Zone es L c i

def ToB (es : History) (L : List Nat) (b c : Nat) (bc : History) (early : Bool) (i : Nat) : Prop :=
  if early then Early es L b bc i ∨ (path i b es ∧ ToC es L c i)
  else path i b es ∨ Late es L b bc i

def Control (es : History) (L : List Nat) (a : Nat) (I F : Pred) : Prop :=
  (∀ i ∈ L, Parents es a i → I i → Area es L a I i ∧ Knows es a i ∧ F i) ∧
    (∀ i ∈ L, Ext L es (Area es L a I) i → Knows es a i ∧ F i)

end RA.Gate
