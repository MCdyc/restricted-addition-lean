import RestrictedAddition.OuterRegions

namespace RA.Outer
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

/-- Encode the two triples, the pair, and the last receiver's two
    regions as the ten coordinates of a single certificate. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f g : Bool}
    {P Q R U S T V W X Y : Pred}
    (aa : Trio es L a b c f P Q R) (bb : Trio es L b c d g U S T)
    (cc : Duo es L c d V W) (dd : Last es L a b c d P X Y)
    (no : NoSend L es d (fun i => Q i ∨ R i)) :
    ∃ M, Certificate es L a b c d f g M := by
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
      decide_eq_true_eq,reaches_spec] using cc.pc i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,and_assoc,Arrive] using dd.pd i hi edge
  · intro i hi j hj edge
    simp only [le,more,need,known,M,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    exact ⟨supplied hi hj edge aa.ep,supplied hi hj edge aa.eq,supplied hi hj edge aa.er,
      supplied hi hj edge bb.ep,supplied hi hj edge bb.eq,supplied hi hj edge bb.er,
      supplied hi hj edge cc.ev,supplied hi hj edge cc.ew,
      supplied hi hj edge dd.ex,supplied hi hj edge dd.ey⟩
  · intro i hi h
    simp only [ban,M,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun q => aa.ma i hi (or_assoc.mp q)) (dd.ma i hi)
  · intro i hi h
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ((z | u) | s) | v
    · exact aa.mb i hi z
    · exact bb.ma i hi (.inl u)
    · exact bb.ma i hi (.inr (.inl s))
    · exact bb.ma i hi (.inr (.inr v))
  · intro i hi h
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    rcases h with (((z | u) | s) | v) | q
    · exact aa.mc i hi z
    · exact bb.mb i hi (.inl u)
    · exact bb.mb i hi (.inr s)
    · exact cc.mc i hi (.inl v)
    · exact cc.mc i hi (.inr q)
  · intro i hi h
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    rcases h with ((((z | u) | s) | v) | x) | y
    · exact no i hi z
    · exact bb.mc i hi (.inl u)
    · exact bb.mc i hi (.inr s)
    · exact cc.md i hi v
    · exact dd.md i hi (.inl x)
    · exact dd.md i hi (.inr y)

end RA.Outer

