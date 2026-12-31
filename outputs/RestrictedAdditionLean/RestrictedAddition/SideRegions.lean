import RestrictedAddition.SideDefs

namespace RA.Side
open Grouped Gate Pair

/-- Four ordinary input regions of a, separated by its three transfers. -/
structure Four (es : History) (L : List Nat) (a b c d : Nat) (f : Order)
    (P Q R U : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ path i c es ∧ path i d es) ∨
    (Q i ∧ path i a es ∧ path i (f.second b c d) es ∧ path i (f.third b c d) es) ∨
    (R i ∧ path i a es ∧ path i (f.third b c d) es) ∨ (U i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es ∧ path i d es
  eq : ∀ i ∈ L, Ext L es Q i →
    path i a es ∧ path i (f.second b c d) es ∧ path i (f.third b c d) es
  er : ∀ i ∈ L, Ext L es R i → path i a es ∧ path i (f.third b c d) es
  eu : ∀ i ∈ L, Ext L es U i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i ∨ U i)
  m1 : NoSend L es (f.first b c d) (fun i => Q i ∨ R i ∨ U i)
  m2 : NoSend L es (f.second b c d) (fun i => R i ∨ U i)
  m3 : NoSend L es (f.third b c d) U

structure Duo (es : History) (L : List Nat) (c d : Nat) (V W : Pred) : Prop where
  pc : ∀ i ∈ L, Parents es c i → (V i ∧ path i c es ∧ path i d es) ∨ (W i ∧ path i c es)
  ev : ∀ i ∈ L, Ext L es V i → path i c es ∧ path i d es
  ew : ∀ i ∈ L, Ext L es W i → path i c es
  mc : NoSend L es c (fun i => V i ∨ W i)
  md : NoSend L es d W

def Arrive (es : History) (b c : Nat) (S : Pred) (i : Nat) :=
  S i ∨ (path i b es ∧ path i c es)

structure Last (es : History) (L : List Nat) (b c d : Nat) (S X Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i →
    (X i ∧ path i d es ∧ Arrive es b c S i) ∨ (Y i ∧ path i d es)
  ex : ∀ i ∈ L, Ext L es X i → path i d es ∧ Arrive es b c S i
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d (fun i => X i ∨ Y i)
  mb : NoSend L es b Y

structure Chain (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  ad : (a,d) ∈ es
  bc : (b,c) ∈ es
  cd : (c,d) ∈ es
  bd : (b,d) ∉ es
  db : (d,b) ∉ es

end RA.Side
