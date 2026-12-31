import RestrictedAddition.FanFirst
import RestrictedAddition.OuterLast

namespace RA.Diamond
open Pair Gate Grouped

structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bd : (b,d) ∈ es
  cd : (c,d) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es
  bc : (b,c) ∉ es
  cb : (c,b) ∉ es

def Arrive (es : History) (c : Nat) (V W : Pred) (i : Nat) :=
  V i ∨ W i ∨ path i c es

structure Middle (es : History) (L : List Nat) (b c d : Nat) (g : Bool)
    (U S T V W : Pred) : Prop where
  pb : ∀ i ∈ L, Parents es b i →
    (U i ∧ path i b es ∧ path i d es ∧ Arrive es c V W i) ∨
    (S i ∧ path i b es ∧ (if g then path i d es else Arrive es c V W i)) ∨
    (T i ∧ path i b es)
  eu : ∀ i ∈ L, Ext L es U i → path i b es ∧ path i d es ∧ Arrive es c V W i
  es' : ∀ i ∈ L, Ext L es S i → path i b es ∧ (if g then path i d es else Arrive es c V W i)
  et : ∀ i ∈ L, Ext L es T i → path i b es
  mb : NoSend L es b (fun i => U i ∨ S i ∨ T i)
  mc : NoSend L es c (fun i => (g = true ∧ S i) ∨ T i)
  md : NoSend L es d (fun i => (g = false ∧ S i) ∨ T i)

end RA.Diamond
