import RestrictedAddition.OuterMiddle

namespace RA.Tail
open Pair Gate Grouped

structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  da : (d,a) ∈ es
  bd : (b,d) ∉ es
  db : (d,b) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es

structure Contact (es : History) (L : List Nat) (a b : Nat) (l : History) : Prop where
  pre : List.IsPrefix l es
  ban : Miss es L a b l
  via : (∀ p ∈ L, (p,a) ∉ l) ∨
    ∃ x ∈ L, Zone es L b x ∧ (a,x) ∈ es ∧ Cargo es L a (Parents l a) (Knows es x)

structure HighContact (es : History) (L : List Nat) (b c d : Nat) (k v : History) : Prop where
  pre : List.IsPrefix v es
  ban : Miss es L d b v
  banC : Miss es L d c v
  via : ∃ x ∈ L, Late es L b k x ∧ (d,x) ∈ es ∧ Cargo es L d (Parents v d) (Knows es x)

structure One (es : History) (L : List Nat) (a : Nat) (P : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i → P i ∧ path i a es
  ep : ∀ i ∈ L, Ext L es P i → path i a es
  ma : NoSend L es a P

structure Two (es : History) (L : List Nat) (a b : Nat) (F P Q : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (P i ∧ path i a es ∧ F i) ∨ (Q i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ F i
  eq : ∀ i ∈ L, Ext L es Q i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i)
  mb : NoSend L es b Q

structure Three (es : History) (L : List Nat) (a b c : Nat) (g : Bool)
    (F G P Q R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ F i ∧ G i) ∨
    (Q i ∧ path i a es ∧ (if g then G i else F i)) ∨ (R i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ F i ∧ G i
  eq : ∀ i ∈ L, Ext L es Q i → path i a es ∧ (if g then G i else F i)
  er : ∀ i ∈ L, Ext L es R i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i)
  mb : NoSend L es b (fun i => (g = true ∧ Q i) ∨ R i)
  mc : NoSend L es c (fun i => (g = false ∧ Q i) ∨ R i)

structure Dagger (es : History) (L : List Nat) (a b c d : Nat) (f g : Bool)
    (P Q R U S T V W X Y : Pred) : Prop where
  aa : Outer.Trio es L a b c f P Q R
  bb : Three es L b c d g (Knows es c)
    (fun i => X i ∨ (path i d es ∧ path i a es)) U S T
  cc : Two es L c d (fun i => X i ∨ (path i d es ∧ path i a es)) V W
  dd : Two es L d a (Knows es a) X Y
  by' : NoSend L es b Y
  cy : NoSend L es c Y

def BowDest (es : History) (a c d : Nat) (z : Bool) (V W X : Pred) (i : Nat) :=
  if z then W i ∨ (path i d es ∧ (V i ∨ path i c es) ∧ path i a es)
  else X i ∨ (path i d es ∧ path i a es)

structure Bow (es : History) (L : List Nat) (a b c d : Nat) (f g z : Bool)
    (P Q R U S T V W X Y : Pred) : Prop where
  aa : Outer.Trio es L a b c f P Q R
  bb : Three es L b c d g (Knows es c) (BowDest es a c d z V W X) U S T
  cc : One es L c V
  dd : Three es L d c a true (fun i => V i ∨ path i c es) (Knows es a) W X Y
  by' : NoSend L es b Y

structure Low (es : History) (L : List Nat) (a b c d : Nat) (f : Bool)
    (P Q R U S T V W X Y : Pred) : Prop where
  aa : Outer.Trio es L a b c f P Q R
  bb : Two es L b c (Knows es c) U S
  cc : Two es L c d (fun i => W i ∨ X i ∨ (path i d es ∧ path i a es)) T V
  dd : Three es L d b a true (fun i => U i ∨ (path i b es ∧ path i c es)) (Knows es a) W X Y
  ds : NoSend L es d S
  cy : NoSend L es c Y

structure High (es : History) (L : List Nat) (a b c d : Nat) (f : Bool)
    (P Q R U S T V W X Y : Pred) : Prop where
  aa : Outer.Trio es L a b c f P Q R
  bb : Two es L b c (Knows es c) U S
  cc : Two es L c d (fun i => W i ∨ (path i d es ∧ (S i ∨ path i b es) ∧ path i a es)) T V
  dd : Three es L d b a true (fun i => S i ∨ path i b es) (Knows es a) W X Y
  cxy : NoSend L es c (fun i => X i ∨ Y i)

end RA.Tail
