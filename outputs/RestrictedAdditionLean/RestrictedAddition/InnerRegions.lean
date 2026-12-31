import RestrictedAddition.OuterMiddle

namespace RA.Inner
open Pair Grouped Gate

structure Chain (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ad : (a,d) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∈ es
  cd : (c,d) ∈ es
  ac : (a,c) ∉ es
  ca : (c,a) ∉ es

def Arrive (es : History) (a b d : Nat) (f z : Bool) (P Q : Pred) (i : Nat) :=
  if f || z then P i ∨ (path i a es ∧ path i b es ∧ path i d es)
  else Q i ∨ (path i a es ∧ path i b es)

structure Third (es : History) (L : List Nat) (a b c d : Nat) (f h z : Bool)
    (P Q V W X : Pred) : Prop where
  pc : ∀ i ∈ L, Parents es c i →
    (V i ∧ path i c es ∧ path i d es ∧ Arrive es a b d f z P Q i) ∨
    (W i ∧ path i c es ∧ (if h then path i d es else Arrive es a b d f z P Q i)) ∨
    (X i ∧ path i c es)
  ev : ∀ i ∈ L, Ext L es V i → path i c es ∧ path i d es ∧ Arrive es a b d f z P Q i
  ew : ∀ i ∈ L, Ext L es W i → path i c es ∧ (if h then path i d es else Arrive es a b d f z P Q i)
  ex : ∀ i ∈ L, Ext L es X i → path i c es
  mc : NoSend L es c (fun i => V i ∨ W i ∨ X i)
  ma : NoSend L es a (fun i => (h = true ∧ W i) ∨ X i)
  md : NoSend L es d (fun i => (h = false ∧ W i) ∨ X i)

structure EndCone (es : History) (L : List Nat) (d : Nat) (Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i → Y i ∧ path i d es
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d Y

end RA.Inner
