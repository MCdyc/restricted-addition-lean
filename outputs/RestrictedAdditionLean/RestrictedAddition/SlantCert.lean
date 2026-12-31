import RestrictedAddition.SlantDefs
import RestrictedAddition.SlantBuild

namespace RA.Slant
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

/-- Encode the two triples, the three regions at C, and the final cone at D. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f g h z : Bool}
    {P Q R U S T V W X Y : Pred}
    (aa : Outer.Trio es L a b d f P Q R)
    (no : NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i))
    (bb : Second es L b c d g U S T Y)
    (cc : Inner.Third es L a b c d f h z P Q V W X) (dd : Inner.EndCone es L d Y) :
    ∃ M, Certificate es L a b c d f g h z M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩
  refine ⟨M,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc,or_assoc] using aa.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,test_branch,reaches_spec,and_assoc,or_assoc] using bb.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_assoc,or_assoc,test_branch,Inner.Arrive] using cc.pc i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,decide_eq_true_eq,reaches_spec]
      using dd.pd i hi edge
  · intro i hi j hj edge
    have ev := supplied hi hj edge cc.ev
    have ew := supplied hi hj edge cc.ew
    simp only [Inner.Arrive,Bool.or_eq_true] at ev ew
    simp only [le,more,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    simp only [test_branch,reaches_spec,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    exact ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge bb.ep,supplied hi hj edge bb.eq,supplied hi hj edge bb.er,
      ev,ew,supplied hi hj edge cc.ex,supplied hi hj edge dd.ey⟩
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with (p | q) | r
    · exact aa.ma i hi (or_assoc.mp p)
    · exact cc.ma i hi (.inl q)
    · exact cc.ma i hi (.inr r)
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with ((p | u) | s) | v
    · exact aa.mb i hi p
    · exact bb.ma i hi (.inl u)
    · exact bb.ma i hi (.inr (.inl s))
    · exact bb.ma i hi (.inr (.inr v))
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with ((((p | u) | s) | v) | q) | x
    · exact no i hi p
    · exact bb.mb i hi (.inl u)
    · exact bb.mb i hi (.inr s)
    · exact cc.mc i hi (.inl v)
    · exact cc.mc i hi (.inr (.inl q))
    · exact cc.mc i hi (.inr (.inr x))
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
    rcases e with ((((p | u) | s) | v) | x) | y
    · exact aa.mc i hi p
    · exact bb.mc i hi (.inl u)
    · exact bb.mc i hi (.inr s)
    · exact cc.md i hi (.inl v)
    · exact cc.md i hi (.inr x)
    · exact dd.md i hi y

end RA.Slant


