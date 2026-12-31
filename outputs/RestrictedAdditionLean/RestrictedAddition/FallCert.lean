import RestrictedAddition.FallDefs
import RestrictedAddition.FallRegions

namespace RA.Fall
open Pair Grouped
open Diagonal (second third)

private theorem supplied {es : History} {L : List Nat} {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (bound : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases ai : A i
  · exact .inl ai
  · exact .inr (bound i hi ⟨ai,j,hj,aj,e⟩)

/-- Encode all ten regions for each chronological order of the two transfers and the virtual cut at A. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f : Side.Order} {z : Bool}
    {P Q R U S T V W X Y : Pred}
    (aa : Four es L a b c d f z P Q R U S X Y)
    (bb : Side.Duo es L b c S T) (no : NoSend L es d T)
    (cc : Side.Duo es L c d V W) (dd : Side.Last es L b c d S X Y) :
    ∃ M, Certificate es L a b c d f z M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩
  have early (i : Nat) :
      ((need f z (M i) (known es a b c d i)).p = true) ↔
        path i a es ∧ path i b es ∧ path i c es ∧ Carry es b c d z S X Y i := by
    cases z <;> simp [need,known,M,Carry,Side.Arrive,reaches_spec,and_assoc]
  have middle (i : Nat) :
      ((need f z (M i) (known es a b c d i)).q = true) ↔
        path i a es ∧ second f (Knows es b) (Knows es c) (Carry es b c d z S X Y) i ∧
          third f (Knows es b) (Knows es c) (Carry es b c d z S X Y) i := by
    cases f <;> cases z <;>
      simp [need,known,M,Carry,Side.Arrive,second,third,Knows,reaches_spec,and_assoc,and_comm]
  have late (i : Nat) :
      ((need f z (M i) (known es a b c d i)).r = true) ↔
        path i a es ∧ third f (Knows es b) (Knows es c) (Carry es b c d z S X Y) i := by
    cases f <;> cases z <;> simp [need,known,M,Carry,Side.Arrive,third,Knows,reaches_spec]
  refine ⟨M,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi edge
    simp only [parents,Bool.or_eq_true,Bool.and_eq_true,early,middle,late]
    simpa only [need,known,M,Bool.and_eq_true,decide_eq_true_eq,reaches_spec,
      and_assoc,or_assoc] using aa.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec] using bb.pc i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec] using cc.pc i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Side.Arrive] using dd.pd i hi edge
  · intro i hi j hj edge
    simp only [le,more,Bool.or_eq_true,early,middle,late]
    simp only [need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec]
    exact ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge aa.eu,supplied hi hj edge bb.ev,supplied hi hj edge bb.ew,
      supplied hi hj edge cc.ev,supplied hi hj edge cc.ew,
      supplied hi hj edge dd.ex,supplied hi hj edge dd.ey⟩
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at e
    exact aa.ma i hi e
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with ((mban | s) | t) | y
    · cases f <;> simp [or_assoc] at mban
      · exact aa.m1 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m2 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
      · exact aa.m3 i hi mban
    · exact bb.mc i hi (.inl s)
    · exact bb.mc i hi (.inr t)
    · exact dd.mb i hi y
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with ((mban | t) | v) | w
    · cases f <;> simp [or_assoc] at mban
      · exact aa.m2 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
    · exact bb.md i hi t
    · exact cc.mc i hi (.inl v)
    · exact cc.mc i hi (.inr w)
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with (((mban | t) | w) | x) | y
    · cases f <;> simp [or_assoc] at mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m1 i hi mban
    · exact no i hi t
    · exact cc.md i hi w
    · exact dd.md i hi (.inl x)
    · exact dd.md i hi (.inr y)

end RA.Fall
