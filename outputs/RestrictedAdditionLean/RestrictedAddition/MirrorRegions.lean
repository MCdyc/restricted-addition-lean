import RestrictedAddition.DiagonalBuild

namespace RA.Mirror
open Pair Grouped Gate Diagonal

/-- Two direct transfers A → B and A → C together with the cut for
    A → D divide A's ordinary inputs into four consecutive intervals. -/
structure Four (es : History) (L : List Nat) (a b c d : Nat) (f : Side.Order) (z : Bool)
    (P Q R U X Y : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ path i c es ∧ Carry es d b z X Y i) ∨
    (Q i ∧ path i a es ∧
      second f (Knows es b) (Knows es c) (Carry es d b z X Y) i ∧
      third f (Knows es b) (Knows es c) (Carry es d b z X Y) i) ∨
    (R i ∧ path i a es ∧
      third f (Knows es b) (Knows es c) (Carry es d b z X Y) i) ∨ (U i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es ∧ Carry es d b z X Y i
  eq : ∀ i ∈ L, Ext L es Q i → path i a es ∧
    second f (Knows es b) (Knows es c) (Carry es d b z X Y) i ∧
    third f (Knows es b) (Knows es c) (Carry es d b z X Y) i
  er : ∀ i ∈ L, Ext L es R i → path i a es ∧
    third f (Knows es b) (Knows es c) (Carry es d b z X Y) i
  eu : ∀ i ∈ L, Ext L es U i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i ∨ U i)
  m1 : NoSend L es (f.first b c d) (fun i => Q i ∨ R i ∨ U i)
  m2 : NoSend L es (f.second b c d) (fun i => R i ∨ U i)
  m3 : NoSend L es (f.third b c d) U

end RA.Mirror

