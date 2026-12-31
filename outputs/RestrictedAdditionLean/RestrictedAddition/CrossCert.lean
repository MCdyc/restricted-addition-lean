import RestrictedAddition.CrossDefs
import RestrictedAddition.CrossRegions

namespace RA.Cross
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

private theorem test_branch {u : Prop} [Decidable u] (x y : Bool) :
    ((if u then x else y) = true) ↔ (if u then x = true else y = true) := by
  split <;> rfl

private theorem expand {es : History} {a b d i : Nat} {P Q : Pred} {f z : Bool}
    (h : Inner.Arrive es a b d f z P Q i) :
    if f then P i ∨ path i a es ∧ path i b es ∧ path i d es
    else P i ∨ Q i ∨ path i a es ∧ path i b es := by
  cases f <;> cases z <;> simp [Inner.Arrive] at h ⊢ <;> grind

/-- The intermediate witness may reach a through either of the first
    two input regions when the transfer to d was earlier. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f h z : Bool}
    {P Q R S T V W U X Y : Pred}
    (aa : Outer.Trio es L a b d f P Q R)
    (noA : NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i))
    (bb : Side.Duo es L b c S T) (noB : NoSend L es d T)
    (cc : Inner.Third es L a b c d f h z P Q V W U) (dd : Side.Last es L b c d S X Y) :
    ∃ M, Certificate es L a b c d f h M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (S i),decide (T i),
     decide (V i),decide (W i),decide (U i),decide (X i),decide (Y i)⟩
  have expandMid {i : Nat} (k : if h then path i d es else Inner.Arrive es a b d f z P Q i) :
      if h then path i d es else
        if f then P i ∨ path i a es ∧ path i b es ∧ path i d es
        else P i ∨ Q i ∨ path i a es ∧ path i b es := by
    split at k
    · rw [ite_eq_left (by assumption)]
      exact k
    · rw [ite_eq_right (by assumption)]
      exact expand k
  refine ⟨M,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc,or_assoc] using aa.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec] using bb.pc i hi edge
  · intro i hi edge
    simp only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_assoc,or_assoc,test_branch]
    rcases cc.pc i hi edge with ⟨v,k,d',e⟩ | ⟨w,k,e⟩ | u
    · exact .inl ⟨v,k,d',expand e⟩
    · exact .inr (.inl ⟨w,k,expandMid e⟩)
    · exact .inr (.inr u)
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_assoc,Side.Arrive] using dd.pd i hi edge
  · intro i hi j hj edge
    simp only [le,more,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    simp only [test_branch,reaches_spec,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      and_assoc,or_assoc]
    refine ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge bb.ev,supplied hi hj edge bb.ew,?_,?_,
      supplied hi hj edge cc.ex,supplied hi hj edge dd.ex,supplied hi hj edge dd.ey⟩
    · intro v
      exact (supplied hi hj edge cc.ev v).imp_right fun q => ⟨q.1,q.2.1,expand q.2.2⟩
    · intro w
      exact (supplied hi hj edge cc.ew w).imp_right fun q => ⟨q.1,expandMid q.2⟩
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rcases k with (p | u) | v
    · exact aa.ma i hi (or_assoc.mp p)
    · exact cc.ma i hi (.inl u)
    · exact cc.ma i hi (.inr v)
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rcases k with ((p | u) | s) | y
    · exact aa.mb i hi p
    · exact bb.mc i hi (.inl u)
    · exact bb.mc i hi (.inr s)
    · exact dd.mb i hi y
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rcases k with (((p | s) | t) | v) | w
    · exact noA i hi p
    · exact bb.md i hi s
    · exact cc.mc i hi (.inl t)
    · exact cc.mc i hi (.inr (.inl v))
    · exact cc.mc i hi (.inr (.inr w))
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    rcases k with ((((p | s) | v) | w) | x) | y
    · exact aa.mc i hi p
    · exact noB i hi s
    · exact cc.md i hi (.inl v)
    · exact cc.md i hi (.inr w)
    · exact dd.md i hi (.inl x)
    · exact dd.md i hi (.inr y)

end RA.Cross
