import RestrictedAddition.TailDefs
import RestrictedAddition.TailRegions

namespace RA.Tail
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

variable {es : History} {L : List Nat} {a b c d : Nat} {f g z : Bool}
  {P Q R U S T V W X Y : Pred}

private noncomputable def encode (P Q R U S T V W X Y : Pred) (i : Nat) : Mask := by
  classical
  exact ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i)⟩

private theorem first_parent (mode : Mode) (aa : Outer.Trio es L a b c f P Q R)
    (i : Nat) (hi : i ∈ L) (e : Parents es a i) :
    (parents mode f (encode P Q R U S T V W X Y i) (known es a b c d i)).a := by
  cases mode <;>
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc,or_assoc] using aa.pa i hi e

private theorem first_ban (mode : Mode) (aa : Outer.Trio es L a b c f P Q R)
    (no : NoSend L es a Y) (i : Nat) (hi : i ∈ L)
    (k : (ban mode f (encode P Q R U S T V W X Y i)).a) : (a,i) ∉ es := by
  cases mode <;> simp only [ban,encode,Bool.or_eq_true,decide_eq_true_eq] at k <;>
    exact k.elim (fun h => aa.ma i hi (or_assoc.mp h)) (no i hi)

theorem assemble_dagger (r : Dagger es L a b c d f g P Q R U S T V W X Y) :
    ∃ M, Certificate es L a b c d (.dagger g) f M := by
  refine ⟨encode P Q R U S T V W X Y,first_parent _ r.aa,?_,?_,?_,?_,
    first_ban _ r.aa r.dd.mb,?_,?_,?_⟩
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,test_branch,
      and_comm,and_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp only [le,more,need,known,encode,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    simp only [test_branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,reaches_spec]
    refine ⟨supplied hi hj e r.aa.ep,supplied hi hj e r.aa.eq,supplied hi hj e r.aa.er,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.bb.er
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · exact supplied hi hj e r.dd.ep
    · exact supplied hi hj e r.dd.eq
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.by' i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.cy i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    have e0 := r.bb.mc i hi
    have e1 := r.cc.mb i hi
    have e2 := r.dd.ma i hi
    grind only

theorem assemble_bow (r : Bow es L a b c d f g z P Q R U S T V W X Y) :
    ∃ M, Certificate es L a b c d (.bow g z) f M := by
  refine ⟨encode P Q R U S T V W X Y,first_parent _ r.aa,?_,?_,?_,?_,
    first_ban _ r.aa (fun i hi e => r.dd.mc i hi (.inr e)),?_,?_,?_⟩
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,test_branch,BowDest,
      and_comm,and_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp only [le,more,need,known,encode,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    simp only [test_branch,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,reaches_spec,and_assoc]
    refine ⟨supplied hi hj e r.aa.ep,supplied hi hj e r.aa.eq,supplied hi hj e r.aa.er,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [BowDest,Knows,and_assoc,or_assoc,and_comm,and_left_comm,ite_true] using
        supplied hi hj e r.bb.ep
    · simpa only [BowDest,Knows,and_assoc,or_assoc,and_comm,and_left_comm,ite_true] using
        supplied hi hj e r.bb.eq
    · simpa only [BowDest,Knows,and_assoc,or_assoc,and_comm,and_left_comm,ite_true] using
        supplied hi hj e r.bb.er
    · exact supplied hi hj e r.cc.ep
    · simpa only [Knows,and_comm,or_assoc] using supplied hi hj e r.dd.ep
    · exact supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.by' i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    have e0 := r.bb.mc i hi
    have e1 := r.dd.ma i hi
    grind only

theorem assemble_low (r : Low es L a b c d f P Q R U S T V W X Y) :
    ∃ M, Certificate es L a b c d .low f M := by
  refine ⟨encode P Q R U S T V W X Y,first_parent _ r.aa,?_,?_,?_,?_,
    first_ban _ r.aa (fun i hi e => r.dd.mc i hi (.inr e)),?_,?_,?_⟩
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp only [le,more,need,known,encode,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    refine ⟨supplied hi hj e r.aa.ep,supplied hi hj e r.aa.eq,supplied hi hj e r.aa.er,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · simpa only [Knows,and_comm,or_assoc] using supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · simpa only [Knows,and_comm,or_assoc] using supplied hi hj e r.dd.ep
    · exact supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.cy i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,decide_eq_true_eq] at k
    have e0 := r.ds i hi
    have e1 := r.cc.mb i hi
    have e2 := r.dd.ma i hi
    grind only

theorem assemble_high (r : High es L a b c d f P Q R U S T V W X Y) :
    ∃ M, Certificate es L a b c d .high f M := by
  refine ⟨encode P Q R U S T V W X Y,first_parent _ r.aa,?_,?_,?_,?_,
    first_ban _ r.aa (fun i hi e => r.dd.mc i hi (.inr e)),?_,?_,?_⟩
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa only [parents,need,known,encode,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,Knows,and_assoc,or_assoc,ite_true,
      and_comm,and_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp only [le,more,need,known,encode,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    refine ⟨supplied hi hj e r.aa.ep,supplied hi hj e r.aa.eq,supplied hi hj e r.aa.er,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · simpa only [Knows,and_comm,or_assoc] using supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · simpa only [Knows,and_comm,or_assoc] using supplied hi hj e r.dd.ep
    · exact supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.cxy i hi
    grind only
  · intro i hi k
    simp only [ban,encode,Bool.or_eq_true,decide_eq_true_eq] at k
    have e0 := r.cc.mb i hi
    have e1 := r.dd.ma i hi
    grind only

end RA.Tail
