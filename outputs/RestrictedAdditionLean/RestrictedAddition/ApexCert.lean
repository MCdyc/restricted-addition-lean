import RestrictedAddition.ApexDefs
import RestrictedAddition.ApexRegions

namespace RA.Apex
open Pair Grouped Side

private theorem supplied {es : History} {L : List Nat} {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (bound : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases ai : A i
  · exact .inl ai
  · exact .inr (bound i hi ⟨ai,j,hj,aj,e⟩)

private theorem middle (f : Order) (cd db : Bool) (m : Mask) (es : History) (i a b c d : Nat) :
    ((need f cd db m (known es a b c d i)).q = true) ↔
      path i a es ∧ path i (f.second b c d) es ∧ path i (f.third b c d) es := by
  cases f <;> simp [need,known,Order.second,Order.third,reaches_spec,and_assoc,and_comm]

private theorem late (f : Order) (cd db : Bool) (m : Mask) (es : History) (i a b c d : Nat) :
    ((need f cd db m (known es a b c d i)).r = true) ↔
      path i a es ∧ path i (f.third b c d) es := by
  cases f <;> simp [need,known,Order.third,reaches_spec]

/-- Encode all ten regions for each chronological order of the three sends from A. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f : Order} {cd db : Bool}
    {P Q R U S T V W X Y : Pred}
    (aa : Four es L a b c d f P Q R U)
    (bb : Duo es L b c S T) (no : db = false → NoSend L es d T)
    (cc : Third es L b c d cd db S T V W X Y) (dd : Last es L b c d db S T X Y)
    (cy : db = true → NoSend L es c Y) :
    ∃ M, Certificate es L a b c d f cd db M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩
  refine ⟨M,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi edge
    simp only [parents,Bool.or_eq_true,Bool.and_eq_true,middle,late]
    simpa only [need,known,M,Bool.and_eq_true,decide_eq_true_eq,reaches_spec,
      and_assoc,or_assoc] using aa.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec] using bb.pc i hi edge
  · intro i hi edge
    cases cd <;> cases db <;> simpa [parents,need,known,M,ToD,ToB,reaches_spec] using cc.pc i hi edge
  · intro i hi edge
    cases db <;> simpa [parents,need,known,M,ToB,reaches_spec] using dd.pd i hi edge
  · intro i hi j hj edge
    cases cd <;> cases db <;> simp only [le,more,Bool.or_eq_true,middle,late] <;>
    simp only [need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_assoc,Bool.false_eq_true,↓reduceIte] <;>
    exact ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge aa.eu,supplied hi hj edge bb.ev,supplied hi hj edge bb.ew,
      supplied hi hj edge cc.ev,supplied hi hj edge cc.ew,
      supplied hi hj edge dd.ex,supplied hi hj edge dd.ey⟩
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at e
    exact aa.ma i hi e
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with ((z | s) | t) | y
    · cases f <;> simp [or_assoc] at z
      · exact aa.m1 i hi z
      · exact aa.m1 i hi z
      · exact aa.m2 i hi z
      · exact aa.m3 i hi z
      · exact aa.m2 i hi z
      · exact aa.m3 i hi z
    · exact bb.mc i hi (.inl s)
    · exact bb.mc i hi (.inr t)
    · exact dd.mb i hi y
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with (((z | t) | v) | w) | y
    · cases f <;> simp [or_assoc] at z
      · exact aa.m2 i hi z
      · exact aa.m3 i hi z
      · exact aa.m1 i hi z
      · exact aa.m1 i hi z
      · exact aa.m3 i hi z
      · exact aa.m2 i hi z
    · exact bb.md i hi t
    · exact cc.mc i hi (.inl v)
    · exact cc.mc i hi (.inr w)
    · simp only [Bool.and_eq_true] at y
      exact cy y.1 i hi (of_decide_eq_true y.2)
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with (((z | t) | w) | x) | y
    · cases f <;> simp [or_assoc] at z
      · exact aa.m3 i hi z
      · exact aa.m2 i hi z
      · exact aa.m3 i hi z
      · exact aa.m2 i hi z
      · exact aa.m1 i hi z
      · exact aa.m1 i hi z
    · simp only [Bool.and_eq_true,Bool.not_eq_true'] at t
      exact no t.1 i hi (of_decide_eq_true t.2)
    · exact cc.md i hi w
    · exact dd.md i hi (.inl x)
    · exact dd.md i hi (.inr y)

end RA.Apex
