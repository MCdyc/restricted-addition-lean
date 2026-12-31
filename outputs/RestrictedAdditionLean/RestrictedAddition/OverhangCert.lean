import RestrictedAddition.OverhangDefs
import RestrictedAddition.OverhangRegions

namespace RA.Overhang
open Pair Grouped

private theorem supplied {es : History} {L : List Nat} {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (bound : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases ai : A i
  · exact .inl ai
  · exact .inr (bound i hi ⟨ai,j,hj,aj,e⟩)

private theorem test_branch {u : Prop} [Decidable u] (x y : Bool) :
    ((if u then x else y) = true) ↔ (if u then x = true else y = true) := by
  split <;> rfl

variable {es : History} {L : List Nat} {a b c d : Nat} {g : Bool}
  {P Q R U S T V W X Y J K : Pred}

private noncomputable def encode (P Q R U S T V W X Y J K : Pred) (i : Nat) : Mask := by
  classical
  exact ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i),
     decide (J i),decide (K i)⟩


theorem assemble_front {flag : Bool} (r : Front es L a b c d flag g P Q R U S T V W X Y J) :
    ∃ M, Certificate es L a b c d (if flag then .ac else .ad) g M := by
  have nback : (if flag then Mode.ac else Mode.ad) ≠ Mode.back := by cases flag <;> decide
  have isac : ((if flag then Mode.ac else Mode.ad) = Mode.ac) ↔ flag = true := by
    cases flag <;> decide
  refine ⟨encode P Q R U S T V W X Y J (fun _ => False),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi e
    cases flag <;> simpa [parents,need,known,encode,test_branch,nback,
      reaches_spec,Knows,ToA,Forward,and_assoc,or_assoc,or_comm,or_left_comm] using r.aa.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,nback,
      reaches_spec,Knows,ToA,Forward,and_assoc,or_assoc,or_comm,or_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,nback,
      reaches_spec,Knows,ToA,Forward,and_assoc,or_assoc,or_comm,or_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,nback,
      reaches_spec,Knows,ToA,Forward,and_assoc,or_assoc,or_comm,or_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp [le,more,need,known,encode,reaches_spec,and_assoc,nback]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · cases flag <;> simpa [Forward,reaches_spec] using supplied hi hj e r.aa.ep
    · exact supplied hi hj e r.aa.eq
    · exact supplied hi hj e r.aa.er
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.bb.er
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · exact supplied hi hj e r.dd.ep
    · exact supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.aa.ej
  · intro i hi k
    simp [ban,encode,nback,isac] at k
    have e0 := r.aa.ma i hi
    have e1 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp [ban,encode,nback,isac] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.by' i hi
    grind only
  · intro i hi k
    simp [ban,encode,nback,isac] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    grind only
  · intro i hi k
    simp [ban,encode,nback,isac] at k
    have e0 := r.dr i hi
    have e1 := r.bb.mc i hi
    have e2 := r.cc.mb i hi
    have e3 := r.dd.ma i hi
    have e4 (h : flag = false) := r.aa.md h i hi
    grind only

theorem assemble_back (r : Back es L a b c d g P Q R U S T V W X Y J K) :
    ∃ M, Certificate es L a b c d .back g M := by
  refine ⟨encode P Q R U S T V W X Y J K,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,
      reaches_spec,Knows,ToA,Outer.Arrive,and_assoc,or_assoc,or_comm,or_left_comm] using r.aa.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,
      reaches_spec,Knows,ToA,Outer.Arrive,and_assoc,or_assoc,or_comm,or_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,
      reaches_spec,Knows,ToA,Outer.Arrive,and_assoc,or_assoc,or_comm,or_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,test_branch,
      reaches_spec,Knows,ToA,Outer.Arrive,and_assoc,or_assoc,or_comm,or_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp [le,more,need,known,encode,reaches_spec,and_assoc,or_assoc]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact supplied hi hj e r.aa.ep
    · exact supplied hi hj e r.aa.eq
    · exact supplied hi hj e r.aa.er
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.bb.er
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · exact supplied hi hj e r.dd.ep
    · exact supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.ej
    · exact supplied hi hj e r.cc.ej
  · intro i hi k
    simp [ban,encode] at k
    have e0 := r.aa.ma i hi
    have e1 := r.dd.mb i hi
    have e2 := r.dd.mc i hi
    have e3 := r.cc.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.by' i hi
    grind only
  · intro i hi k
    simp [ban,encode] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    grind only
  · intro i hi k
    simp [ban,encode] at k
    have e0 := r.dr i hi
    have e1 := r.bb.mc i hi
    have e2 := r.cc.mb i hi
    have e3 := r.dd.ma i hi
    grind only

end RA.Overhang
