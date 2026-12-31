import RestrictedAddition.GatePivot

namespace RA.Wheel
open Pair Grouped Gate

/-- Six families of ordinary ancestors for a cyclic order of the three cuts. -/
structure Wheel (es : History) (L : List Nat) (a b c : Nat)
    (P Q U V W R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ (path i b es ∨ V i)) ∨ (Q i ∧ path i a es)
  pb : ∀ i ∈ L, Parents es b i →
    (U i ∧ path i b es ∧ (path i c es ∨ W i ∨ R i)) ∨ (V i ∧ path i b es)
  pc : ∀ i ∈ L, Parents es c i →
    (W i ∧ path i c es ∧ (P i ∨ (path i a es ∧ (path i b es ∨ V i)))) ∨ (R i ∧ path i c es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ (path i b es ∨ V i)
  eq : ∀ i ∈ L, Ext L es Q i → path i a es
  eu : ∀ i ∈ L, Ext L es U i → path i b es ∧ (path i c es ∨ W i ∨ R i)
  ev : ∀ i ∈ L, Ext L es V i → path i b es
  ew : ∀ i ∈ L, Ext L es W i → path i c es ∧ (P i ∨ (path i a es ∧ (path i b es ∨ V i)))
  er : ∀ i ∈ L, Ext L es R i → path i c es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i)
  mb : NoSend L es b (fun i => Q i ∨ U i ∨ V i)
  mc : NoSend L es c (fun i => Q i ∨ V i ∨ W i ∨ R i)

end RA.Wheel
