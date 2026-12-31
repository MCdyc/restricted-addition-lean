import RestrictedAddition.OuterDefs

namespace RA.Outer
open Pair Grouped Gate

/-- A family of cones for the first of two outgoing operations.
The first coordinate of the Boolean flag selects the earlier target. -/
structure Trio (es : History) (L : List Nat) (a b c : Nat) (f : Bool)
    (P Q R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ path i c es) ∨
    (Q i ∧ path i a es ∧ path i (if f then c else b) es) ∨ (R i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es
  eq : ∀ i ∈ L, Ext L es Q i → path i a es ∧ path i (if f then c else b) es
  er : ∀ i ∈ L, Ext L es R i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i)
  mb : NoSend L es b (fun i => (f = true ∧ Q i) ∨ R i)
  mc : NoSend L es c (fun i => (f = false ∧ Q i) ∨ R i)

structure Duo (es : History) (L : List Nat) (c d : Nat) (V W : Pred) : Prop where
  pc : ∀ i ∈ L, Parents es c i → (V i ∧ path i c es ∧ path i d es) ∨ (W i ∧ path i c es)
  ev : ∀ i ∈ L, Ext L es V i → path i c es ∧ path i d es
  ew : ∀ i ∈ L, Ext L es W i → path i c es
  mc : NoSend L es c (fun i => V i ∨ W i)
  md : NoSend L es d W

def Arrive (es : History) (a b c : Nat) (P : Pred) (i : Nat) :=
  P i ∨ (path i a es ∧ path i b es ∧ path i c es)

structure Last (es : History) (L : List Nat) (a b c d : Nat) (P X Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i →
    (X i ∧ path i d es ∧ Arrive es a b c P i) ∨ (Y i ∧ path i d es)
  ex : ∀ i ∈ L, Ext L es X i → path i d es ∧ Arrive es a b c P i
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d (fun i => X i ∨ Y i)
  ma : NoSend L es a Y

structure Chain (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∈ es
  cd : (c,d) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es

end RA.Outer
