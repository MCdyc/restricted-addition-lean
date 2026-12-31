import RestrictedAddition.RelayDefs
import RestrictedAddition.FanRegions

namespace RA.Relay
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

/-- Encode the ten regions and their transfer conditions in a certificate. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f g h z : Bool}
    {P Q R U S T V W X Y : Pred}
    (aa : Outer.Trio es L a b c f P Q R) (bb : Outer.Trio es L b c d g U S T)
    (cc : Inner.EndCone es L c V) (dd : Fan.Double es L a b c d f h z P Q V W X Y)
    (no : NoSend L es d (fun i => (f = true ∧ Q i) ∨ R i)) :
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
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc,or_assoc] using bb.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec] using cc.pd i hi edge
  · intro i hi edge
    have aux := dd.pd i hi edge
    simp only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_assoc,or_assoc,test_branch,Inner.Arrive] at aux ⊢
    grind
  · intro i hi j hj edge
    have ew := supplied hi hj edge dd.ew
    have ex := supplied hi hj edge dd.ex
    simp only [Inner.Arrive,Bool.or_eq_true] at ew ex
    simp only [le,more,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    simp only [test_branch,reaches_spec,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    refine ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge bb.ep,supplied hi hj edge bb.eq,supplied hi hj edge bb.er,
      supplied hi hj edge cc.ey,?_,ex,supplied hi hj edge dd.ey⟩
    intro hjw
    rcases ew hjw with w | ⟨p,v,r⟩
    · exact .inl w
    · exact .inr ⟨p,r,v⟩
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rcases k with (q | x) | y
    · exact aa.ma i hi (or_assoc.mp q)
    · exact dd.ma i hi (.inl x)
    · exact dd.ma i hi (.inr y)
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rcases k with ((z | u) | s) | v
    · exact aa.mb i hi z
    · exact bb.ma i hi (.inl u)
    · exact bb.ma i hi (.inr (.inl s))
    · exact bb.ma i hi (.inr (.inr v))
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    rcases k with ((((z | u) | s) | v) | x) | y
    · exact aa.mc i hi z
    · exact bb.mb i hi (.inl u)
    · exact bb.mb i hi (.inr s)
    · exact cc.md i hi v
    · exact dd.mc i hi (.inl x)
    · exact dd.mc i hi (.inr y)
  · intro i hi k
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    rcases k with ((((z | u) | s) | v) | x) | y
    · exact no i hi z
    · exact bb.mc i hi (.inl u)
    · exact bb.mc i hi (.inr s)
    · exact dd.md i hi (.inl v)
    · exact dd.md i hi (.inr (.inl x))
    · exact dd.md i hi (.inr (.inr y))

end RA.Relay



