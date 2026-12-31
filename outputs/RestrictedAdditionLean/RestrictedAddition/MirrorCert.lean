import RestrictedAddition.MirrorDefs
import RestrictedAddition.MirrorRegions

namespace RA.Mirror
open Pair Grouped Diagonal

private theorem supplied {es : History} {L : List Nat} {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (bound : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases ai : A i
  · exact .inl ai
  · exact .inr (bound i hi ⟨ai,j,hj,aj,e⟩)

/-- Encode all ten regions for each chronological order of the two transfers and the virtual cut at A. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f : Side.Order} {z : Bool}
    {P Q R U S T V W X Y : Pred}
    (aa : Four es L a b c d f z P Q R U X Y)
    (bb : Side.Duo es L b c S T) (cc : Side.Last es L d b c X V W)
    (dd : Side.Duo es L d b X Y) (no : NoSend L es c Y) :
    ∃ M, Certificate es L a b c d f z M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩
  have early (i : Nat) :
      ((need f z (M i) (known es a b c d i)).p = true) ↔
        path i a es ∧ path i b es ∧ path i c es ∧ Carry es d b z X Y i := by
    cases z <;> simp [need,known,M,Carry,reaches_spec,and_assoc,and_comm]
  have middle (i : Nat) :
      ((need f z (M i) (known es a b c d i)).q = true) ↔
        path i a es ∧ second f (Knows es b) (Knows es c) (Carry es d b z X Y) i ∧
          third f (Knows es b) (Knows es c) (Carry es d b z X Y) i := by
    cases f <;> cases z <;>
      simp [need,known,M,Carry,second,third,Knows,reaches_spec,and_assoc,and_comm]
  have late (i : Nat) :
      ((need f z (M i) (known es a b c d i)).r = true) ↔
        path i a es ∧ third f (Knows es b) (Knows es c) (Carry es d b z X Y) i := by
    cases f <;> cases z <;> simp [need,known,M,Carry,third,Knows,reaches_spec,and_comm]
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
      decide_eq_true_eq,reaches_spec,Side.Arrive,and_comm] using cc.pd i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_comm] using dd.pc i hi edge
  · intro i hi j hj edge
    simp only [le,more,Bool.or_eq_true,early,middle,late]
    simp only [need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec]
    rw [@and_comm (path i b es) (path i d es)]
    exact ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge aa.eu,supplied hi hj edge bb.ev,supplied hi hj edge bb.ew,
      supplied hi hj edge cc.ex,supplied hi hj edge cc.ey,
      supplied hi hj edge dd.ev,supplied hi hj edge dd.ew⟩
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
    · exact dd.md i hi y
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with (((mban | t) | v) | w) | y
    · cases f <;> simp [or_assoc] at mban
      · exact aa.m2 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
    · exact bb.md i hi t
    · exact cc.md i hi (.inl v)
    · exact cc.md i hi (.inr w)
    · exact no i hi y
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with ((mban | w) | x) | y
    · cases f <;> simp [or_assoc] at mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
      · exact aa.m3 i hi mban
      · exact aa.m2 i hi mban
      · exact aa.m1 i hi mban
      · exact aa.m1 i hi mban
    · exact cc.mb i hi w
    · exact dd.mc i hi (.inl x)
    · exact dd.mc i hi (.inr y)

end RA.Mirror


