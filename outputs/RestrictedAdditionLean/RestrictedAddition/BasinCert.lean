import RestrictedAddition.BasinDefs
import RestrictedAddition.BasinRegions

namespace RA.Basin
open Pair Grouped

private theorem supplied {es : History} {L : List Nat} {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (bound : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases ai : A i
  · exact .inl ai
  · exact .inr (bound i hi ⟨ai,j,hj,aj,e⟩)

private theorem branch {u : Prop} [Decidable u] (x y : Bool) :
    ((if u then x else y) = true) ↔ (if u then x = true else y = true) := by
  split <;> rfl

private theorem arrives_iff (es : History) (i u a : Nat) (f : Bool) (j : Target)
    (P Q R F : Pred) [Decidable (P i)] [Decidable (Q i)] [Decidable (R i)]
    {v : Bool} (h : v = true ↔ F i) :
    (arrives f j (decide (P i)) (decide (Q i)) (decide (R i))
      (reaches i u es) (reaches i a es) v = true) ↔ Arrive es u a f j F P Q R i := by
  cases j <;> simp [arrives,Arrive,h,reaches_spec,and_assoc]

/-- Encode the ordinary cone at the sink and the three ordered splits.
Each virtual transfer uses one of the three regions of its receiver. -/
theorem assemble {es : History} {L : List Nat} {a b c d : Nat} {f g h : Bool} {cd db : Target}
    {P Q R U S T V W X Y : Pred}
    (aa : Inner.EndCone es L a P) (bb : Trio es L b a c f (Knows es c) Q R U)
    (cc : Trio es L c a d g (ToD es a b c d f h cd db Q R U W X Y) S T V)
    (dd : Trio es L d a b h (ToB es a b c f db Q R U) W X Y)
    (ed : early f db = true → NoSend L es d (fun i => (f = false ∧ R i) ∨ U i))
    (lc : early f db = false → NoSend L es c (fun i => (h = false ∧ X i) ∨ Y i)) :
    ∃ M, Certificate es L a b c d f g h cd db M := by
  classical
  let M : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩
  have wb (i : Nat) := arrives_iff es i b a f db Q R U (Knows es c) (reaches_spec i c es)
  have wd (i : Nat) := arrives_iff es i d a h cd W X Y (ToB es a b c f db Q R U) (wb i)
  refine ⟨M,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,decide_eq_true_eq,reaches_spec]
      using aa.pd i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,branch,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc] using bb.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,branch,
      decide_eq_true_eq,reaches_spec,wd,ToD,and_assoc,or_assoc] using cc.pa i hi edge
  · intro i hi edge
    simpa only [parents,need,known,M,Bool.and_eq_true,Bool.or_eq_true,branch,
      decide_eq_true_eq,reaches_spec,wb,ToB,and_assoc,or_assoc] using dd.pa i hi edge
  · intro i hi j hj edge
    simp only [le,more,need,known,M,Bool.and_eq_true,Bool.or_eq_true,branch,
      decide_eq_true_eq,reaches_spec,wb,wd,and_assoc]
    exact ⟨supplied hi hj edge aa.ey,
      supplied hi hj edge bb.ep,supplied hi hj edge bb.eq,supplied hi hj edge bb.er,
      supplied hi hj edge cc.ep,supplied hi hj edge cc.eq,supplied hi hj edge cc.er,
      supplied hi hj edge dd.ep,supplied hi hj edge dd.eq,supplied hi hj edge dd.er⟩
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with ((p | q) | s) | w
    · exact aa.md i hi p
    · exact bb.mb i hi q
    · exact cc.mb i hi s
    · exact dd.mb i hi w
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
    exact e.elim (fun z => bb.ma i hi (or_assoc.mp z)) (dd.mc i hi)
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
    rcases e with (z | q) | ⟨l,y⟩
    · exact cc.ma i hi (or_assoc.mp z)
    · exact bb.mc i hi q
    · exact lc l i hi y
  · intro i hi e
    simp only [ban,M,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at e
    rcases e with (z | q) | ⟨l,y⟩
    · exact dd.ma i hi (or_assoc.mp z)
    · exact cc.mc i hi q
    · exact ed l i hi y

end RA.Basin
