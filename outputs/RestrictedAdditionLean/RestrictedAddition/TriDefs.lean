import RestrictedAddition.Allocation

namespace RA.Tri
open Pair Grouped

def J (P U W : Pred) : Pred := fun i => P i ∨ U i ∨ W i
def K (P U V W : Pred) : Pred := fun i => V i ∨ ((P i ∨ U i) ∧ W i)
def Z (P Q U V W : Pred) : Pred := fun i => Q i ∨ (P i ∧ (U i ∨ (V i ∧ W i)))

noncomputable def slots (es : History) (L : List Nat) (S : Pred) (q : Nat) :=
  min (num L S) (q - num L (Ext L es S))

noncomputable def cost (es : History) (L : List Nat) (P Q U V W : Pred) (t : Nat) :=
  slots es L (J P U W) (t-2) + slots es L (K P U V W) (t-1) +
    slots es L (Z P Q U V W) (t-1)

structure Split (es : History) (L : List Nat) (a b : Nat) (P Q : Pred) (T : Pred) : Prop where
  early : ∀ i ∈ L, Parents es a i → (P i ∧ T i) ∨ (Q i ∧ Knows es a i)
  extP : ∀ i ∈ L, Ext L es P i → T i
  extQ : ∀ i ∈ L, Ext L es Q i → Knows es a i
  missP : NoSend L es a P
  missQ : NoSend L es a Q
  missB : NoSend L es b Q

structure Cut (es : History) (L : List Nat) (a b c : Nat) (P Q U V W : Pred) : Prop where
  fst : Split es L a b P Q (fun i => Knows es a i ∧ Knows es b i ∧ Knows es c i)
  snd : Split es L b c U V (fun i => Knows es b i ∧ Knows es c i)
  cw : ∀ i ∈ L, Parents es c i → W i ∧ Knows es c i
  extW : ∀ i ∈ L, Ext L es W i → Knows es c i
  missW : NoSend L es c W

end RA.Tri
