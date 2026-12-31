import RestrictedAddition.ReflexDefs
import RestrictedAddition.ReflexRegions

namespace RA.Reflex
open Pair Grouped

private theorem supplied {es : History} {L : List Nat} {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (bound : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases ai : A i
  · exact .inl ai
  · exact .inr (bound i hi ⟨ai,j,hj,aj,e⟩)

private theorem reaches_later (f : Bool) (i b c : Nat) (es : History) :
    ((if f then reaches i c es else reaches i b es) = true) ↔
      path i (if f then c else b) es := by
  cases f <;> simp [reaches_spec]

/-- Match the virtual target in a's three regions and the two possible
    orders of the outgoing transfers at d. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f h : Bool} {j : Target}
    {P Q R U S T V W X Y : Pred}
    (aa : Outer.Trio es L a b c f P Q R) (bb : Side.Duo es L b c U S)
    (cc : Third es L a b c d f h j P Q R T V W X)
    (dd : Fourth es L a b c d f h j P Q R W X Y) :
    ∃ M, Certificate es L a b c d f h j M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩
  have third (i : Nat) :
      ((need f h j (M i) (known es a b c d i)).t = true) ↔
      path i c es ∧ Carry es a b c d f h j P Q R W X i := by
    cases j <;> cases f <;> simp [need,known,M,reaches_spec,Carry,Arrive,
      and_assoc,or_assoc,and_comm,and_left_comm]
  have early (i : Nat) :
      ((need f h j (M i) (known es a b c d i)).w = true) ↔
      path i d es ∧ path i b es ∧ Arrive es a b c f j P Q R i := by
    cases j <;> cases f <;> simp [need,known,M,reaches_spec,Arrive,and_assoc,and_comm,and_left_comm]
  have late (i : Nat) :
      ((need f h j (M i) (known es a b c d i)).x = true) ↔
      path i d es ∧ (if h then path i b es else Arrive es a b c f j P Q R i) := by
    cases j <;> cases f <;> cases h <;> simp [need,known,M,reaches_spec,Arrive,and_assoc]
  refine ⟨M,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc,or_assoc] using aa.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec] using bb.pc i hi edge
  · intro i hi edge
    simp only [parents,Bool.or_eq_true,Bool.and_eq_true,third]
    simpa only [need,known,M,decide_eq_true_eq,reaches_spec] using cc.pc i hi edge
  · intro i hi edge
    simp only [parents,Bool.or_eq_true,Bool.and_eq_true,early,late]
    simpa only [need,known,M,decide_eq_true_eq,reaches_spec,or_assoc] using dd.pd i hi edge
  · intro i hi k hk edge
    simp only [le,more,Bool.or_eq_true,third,early,late]
    simp only [need,known,M,Bool.and_eq_true,decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    exact ⟨supplied hi hk edge aa.ep,supplied hi hk edge aa.eq,supplied hi hk edge aa.er,
      supplied hi hk edge bb.ev,supplied hi hk edge bb.ew,supplied hi hk edge cc.et,
      supplied hi hk edge cc.ev,supplied hi hk edge dd.ew,supplied hi hk edge dd.ex,
      supplied hi hk edge dd.ey⟩
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rcases k with (p | x) | y
    · exact aa.ma i hi (or_assoc.mp p)
    · exact dd.ma i hi (.inl x)
    · exact dd.ma i hi (.inr y)
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    rcases k with (((p | u) | s) | x) | y
    · exact aa.mb i hi p
    · exact bb.mc i hi (.inl u)
    · exact bb.mc i hi (.inr s)
    · exact dd.mb i hi (.inl x)
    · exact dd.mb i hi (.inr y)
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    rcases k with ((((p | s) | t) | v) | x) | y
    · exact aa.mc i hi p
    · exact bb.md i hi s
    · exact cc.mc i hi (.inl t)
    · exact cc.mc i hi (.inr v)
    · exact dd.mc i hi (.inl x)
    · exact dd.mc i hi (.inr y)
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at k
    exact k.elim (cc.md i hi) (dd.md i hi)

end RA.Reflex
