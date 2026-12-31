import RestrictedAddition.FanDefs

namespace RA.Fan
open Pair Grouped Gate

structure ToA (es : History) (L : List Nat) (a b c d : Nat) (f z : Bool)
    (P Q : Pred) (l : History) : Prop where
  pre : List.IsPrefix l es
  late : NoSend L es a (Gate.Late es L d l)
  pass : Cargo es L d (Parents l d) (Inner.Arrive es a b c f z P Q)

structure Double (es : History) (L : List Nat) (a b c d : Nat) (f h z : Bool)
    (P Q V W X Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i →
    (W i ∧ path i d es ∧ (V i ∨ path i c es) ∧ Inner.Arrive es a b c f z P Q i) ∨
    (X i ∧ path i d es ∧ (if h then (V i ∨ path i c es) else Inner.Arrive es a b c f z P Q i)) ∨
    (Y i ∧ path i d es)
  ew : ∀ i ∈ L, Ext L es W i → path i d es ∧ (V i ∨ path i c es) ∧ Inner.Arrive es a b c f z P Q i
  ex : ∀ i ∈ L, Ext L es X i → path i d es ∧ (if h then (V i ∨ path i c es) else Inner.Arrive es a b c f z P Q i)
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d (fun i => W i ∨ X i ∨ Y i)
  ma : NoSend L es a (fun i => (h = true ∧ X i) ∨ Y i)
  mc : NoSend L es c (fun i => (h = false ∧ X i) ∨ Y i)

structure EndD (es : History) (L : List Nat) (a b c d : Nat) (f z : Bool) (P Q X Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i →
    (X i ∧ path i d es ∧ Inner.Arrive es a b c f z P Q i) ∨ (Y i ∧ path i d es)
  ex : ∀ i ∈ L, Ext L es X i → path i d es ∧ Inner.Arrive es a b c f z P Q i
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d (fun i => X i ∨ Y i)
  ma : NoSend L es a Y

def Carry (es : History) (a b c d : Nat) (f h z : Bool) (P Q X Y : Pred) (i : Nat) :=
  if h then X i ∨ (path i d es ∧ Inner.Arrive es a b c f z P Q i)
  else Y i ∨ path i d es

structure Through (es : History) (L : List Nat) (a b c d : Nat) (f h z : Bool)
    (P Q V W X Y : Pred) : Prop where
  pc : ∀ i ∈ L, Parents es c i →
    (V i ∧ path i c es ∧ Carry es a b c d f h z P Q X Y i) ∨ (W i ∧ path i c es)
  ev : ∀ i ∈ L, Ext L es V i → path i c es ∧ Carry es a b c d f h z P Q X Y i
  ew : ∀ i ∈ L, Ext L es W i → path i c es
  mc : NoSend L es c (fun i => V i ∨ W i)
  md : NoSend L es d W

end RA.Fan
