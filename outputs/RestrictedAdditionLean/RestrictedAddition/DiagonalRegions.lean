import RestrictedAddition.CrossRegions
import RestrictedAddition.DiagonalDefs

namespace RA.Diagonal
open Grouped Gate Pair

/-- The contact into C lands either in the earlier cone V or in the later cone W. -/
def Carry (es : History) (c d : Nat) (z : Bool) (V W : Pred) (i : Nat) : Prop :=
  if z then V i ∨ (path i c es ∧ path i d es) else W i ∨ path i c es

def firstPred (f : Side.Order) (b c d : Pred) : Pred :=
  match f with
  | .bcd | .bdc => b
  | .cbd | .cdb => c
  | .dbc | .dcb => d

def second (f : Side.Order) (b c d : Pred) : Pred :=
  match f with
  | .bcd | .dcb => c
  | .bdc | .cdb => d
  | .cbd | .dbc => b

def third (f : Side.Order) (b c d : Pred) : Pred :=
  match f with
  | .bcd | .cbd => d
  | .bdc | .dbc => c
  | .cdb | .dcb => b

/-- Four ordinary input regions of a, separated by two transfers and a virtual cut. -/
structure Four (es : History) (L : List Nat) (a b c d : Nat) (f : Side.Order) (z : Bool)
    (P Q R U V W : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ Carry es c d z V W i ∧ path i d es) ∨
    (Q i ∧ path i a es ∧
      second f (Knows es b) (Carry es c d z V W) (Knows es d) i ∧
      third f (Knows es b) (Carry es c d z V W) (Knows es d) i) ∨
    (R i ∧ path i a es ∧
      third f (Knows es b) (Carry es c d z V W) (Knows es d) i) ∨ (U i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ Carry es c d z V W i ∧ path i d es
  eq : ∀ i ∈ L, Ext L es Q i →
    path i a es ∧
      second f (Knows es b) (Carry es c d z V W) (Knows es d) i ∧
      third f (Knows es b) (Carry es c d z V W) (Knows es d) i
  er : ∀ i ∈ L, Ext L es R i → path i a es ∧
      third f (Knows es b) (Carry es c d z V W) (Knows es d) i
  eu : ∀ i ∈ L, Ext L es U i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i ∨ U i)
  m1 : NoSend L es (f.first b c d) (fun i => Q i ∨ R i ∨ U i)
  m2 : NoSend L es (f.second b c d) (fun i => R i ∨ U i)
  m3 : NoSend L es (f.third b c d) U

end RA.Diagonal
