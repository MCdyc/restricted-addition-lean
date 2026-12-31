import RestrictedAddition.CrossRegions

namespace RA.Slant
open Pair Grouped Gate

/-- Split the inputs to b at the transfer to c and the cut witnessing
    the direction from b to d. For the latter, reaching d's cone suffices. -/
structure Second (es : History) (L : List Nat) (b c d : Nat) (g : Bool)
    (U S T Y : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es b i →
    (U i ∧ path i b es ∧ path i c es ∧ (Y i ∨ path i d es)) ∨
    (S i ∧ path i b es ∧ (if g then Y i ∨ path i d es else path i c es)) ∨
    (T i ∧ path i b es)
  ep : ∀ i ∈ L, Ext L es U i → path i b es ∧ path i c es ∧ (Y i ∨ path i d es)
  eq : ∀ i ∈ L, Ext L es S i → path i b es ∧ (if g then Y i ∨ path i d es else path i c es)
  er : ∀ i ∈ L, Ext L es T i → path i b es
  ma : NoSend L es b (fun i => U i ∨ S i ∨ T i)
  mb : NoSend L es c (fun i => (g = true ∧ S i) ∨ T i)
  mc : NoSend L es d (fun i => (g = false ∧ S i) ∨ T i)

end RA.Slant

