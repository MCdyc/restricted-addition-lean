import RestrictedAddition.RemainingOrders

namespace RA.Five
open Gate Pair Grouped

/-- late = true is case two in the five-region argument. -/
def Send (late : Bool) (es : History) (a b : Nat) (P Q U : Pred) : Pred :=
  fun i => if late then Q i ∨ path i a es else P i ∨ (path i a es ∧ (path i b es ∨ U i))

structure Cert (es : History) (L : List Nat) (a b c : Nat)
    (late : Bool) (P Q U W R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ (path i b es ∨ U i)) ∨ (Q i ∧ path i a es)
  pb : ∀ i ∈ L, Parents es b i → U i ∧ path i b es
  pc : ∀ i ∈ L, Parents es c i →
    (W i ∧ path i c es ∧ Send late es a b P Q U i) ∨ (R i ∧ path i c es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ (path i b es ∨ U i)
  eq : ∀ i ∈ L, Ext L es Q i → path i a es
  eu : ∀ i ∈ L, Ext L es U i → path i b es
  ew : ∀ i ∈ L, Ext L es W i → path i c es ∧ Send late es a b P Q U i
  er : ∀ i ∈ L, Ext L es R i → path i c es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i)
  mb : NoSend L es b (fun i => Q i ∨ U i ∨ (late = true ∧ R i))
  mc : NoSend L es c (fun i => W i ∨ R i)
  bc : late = true → (b,c) ∉ es

def X (late : Bool) (P Q U W _R : Pred) : Pred := fun i =>
  if late then P i ∨ Q i ∨ W i else Q i ∨ (U i ∧ (P i ∨ W i))
def Y (late : Bool) (P Q U W _R : Pred) : Pred := fun i =>
  if late then U i ∨ P i ∧ (Q i ∨ W i) else P i ∨ U i ∨ W i
def Z (late : Bool) (P Q U W R : Pred) : Pred := fun i =>
  if late then R i ∨ Q i ∧ W i ∨ P i ∧ U i ∧ W i else R i ∨ P i ∧ W i ∨ Q i ∧ U i ∧ W i

def ka (late : Bool) : Nat := if late then 2 else 1
def kc (late : Bool) : Nat := if late then 0 else 1

end RA.Five
