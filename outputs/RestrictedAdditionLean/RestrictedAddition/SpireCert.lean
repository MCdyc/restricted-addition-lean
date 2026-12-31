import RestrictedAddition.SpireDefs
import RestrictedAddition.SpireRegions

namespace RA.Spire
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

variable {es : History} {L : List Nat} {a b c d : Nat} {f h z : Bool}
  {P Q R U S T V W X Y J K : Pred}

private noncomputable def encode (P Q R U S T V W X Y J K : Pred) (i : Nat) : Mask := by
  classical
  exact ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (S i),
     decide (T i),decide (V i),decide (W i),decide (X i),decide (Y i),
     decide (J i),decide (K i)⟩

/-- The A-contact at D may target the middle region only when AB was first. -/
def modeAB (f z : Bool) : Mode :=
  if z then if f then .abP1 else .abP0 else .abQ

def modeBA (f : Bool) : Mode := if f then .ba1 else .ba0

@[simp] theorem caps_modeAB (f z : Bool) : caps (modeAB f z) = ⟨0,2,3,1⟩ := by
  cases f <;> cases z <;> rfl

@[simp] theorem caps_modeBA (f : Bool) : caps (modeBA f) = ⟨0,1,3,2⟩ := by
  cases f <;> rfl

private theorem ab_fields (f z : Bool) (ok : z = true ∨ f = true) :
    first (modeAB f z) = f ∧ toQ (modeAB f z) = !z ∧ ab (modeAB f z) = true ∧
    modeAB f z ≠ .ac ∧ modeAB f z ≠ .ca := by
  cases f <;> cases z <;> simp_all [modeAB,first,toQ,ab]

private theorem ba_fields (f : Bool) :
    first (modeBA f) = f ∧ toQ (modeBA f) = false ∧ ab (modeBA f) = false ∧
    modeBA f ≠ .ac ∧ modeBA f ≠ .ca := by
  cases f <;> simp [modeBA,first,toQ,ab]

theorem assemble_ab (r : AB es L a b c d f z h P Q R U S T V W X Y J) :
    ∃ M, Certificate es L a b c d (modeAB f z) h M := by
  obtain ⟨hfirst,hq,hab,nac,nca⟩ := ab_fields f z r.ok
  refine ⟨encode P Q R U S T V W X Y J (fun _ => False),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.aa.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.cc.pa i hi e
  · intro i hi e
    cases z <;> simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp [le,more,need,known,encode,hfirst,hq,hab,nac,nca,reaches_spec,and_assoc]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact supplied hi hj e r.aa.ep
    · exact supplied hi hj e r.aa.eq
    · exact supplied hi hj e r.aa.er
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · cases z <;> simpa [ToA,ToB] using supplied hi hj e r.dd.ep
    · cases z <;> simpa [ToA,ToB] using supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
    · exact supplied hi hj e r.cc.ej
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.aa.ma i hi
    have e1 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.dd.mc i hi
    have e3 := r.cc.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    grind only
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.dr i hi
    have e1 := r.ds i hi
    have e2 := r.cc.mb i hi
    have e3 := r.dd.ma i hi
    grind only

theorem assemble_ba (r : BA es L a b c d f h P Q R U S T V W X Y J) :
    ∃ M, Certificate es L a b c d (modeBA f) h M := by
  obtain ⟨hfirst,hq,hab,nac,nca⟩ := ba_fields f
  refine ⟨encode P Q R U S T V W X Y J (fun _ => False),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.aa.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,hfirst,hq,hab,nac,nca,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp [le,more,need,known,encode,hfirst,hq,hab,nac,nca,reaches_spec,and_assoc,or_assoc]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact supplied hi hj e r.aa.ep
    · exact supplied hi hj e r.aa.eq
    · exact supplied hi hj e r.aa.er
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · simpa [ToA,ToB] using supplied hi hj e r.dd.ep
    · simpa [ToA,ToB] using supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
    · exact supplied hi hj e r.bb.ej
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.aa.ma i hi
    have e1 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.dd.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.bb.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,hfirst,hq] at k
    have e0 := r.dr i hi
    have e1 := r.ds i hi
    have e2 := r.cc.mb i hi
    have e3 := r.dd.ma i hi
    grind only

theorem assemble_ac (r : AC es L a b c d h P Q R U S T V W X Y J K) :
    ∃ M, Certificate es L a b c d .ac h M := by
  refine ⟨encode P Q R U S T V W X Y J K,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.aa.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp [le,more,need,known,encode,first,toQ,ab,reaches_spec,and_assoc,or_assoc]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?__⟩
    · exact supplied hi hj e r.aa.ep
    · exact supplied hi hj e r.aa.eq
    · exact supplied hi hj e r.aa.er
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · simpa [ToA,ToB] using supplied hi hj e r.dd.ep
    · simpa [ToA,ToB] using supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
    · exact supplied hi hj e r.bb.ej
    · exact supplied hi hj e r.aa.ek
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.aa.ma i hi
    have e1 := r.dd.mb i hi
    grind only
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.dd.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.bb.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.dr i hi
    have e1 := r.ds i hi
    have e2 := r.cc.mb i hi
    have e3 := r.dd.ma i hi
    grind only

theorem assemble_ca (r : CA es L a b c d h P Q R U S T V W X Y J K) :
    ∃ M, Certificate es L a b c d .ca h M := by
  refine ⟨encode P Q R U S T V W X Y J K,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.aa.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.bb.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.cc.pa i hi e
  · intro i hi e
    simpa [parents,need,known,encode,first,toQ,ab,test_branch,
      reaches_spec,Knows,ToA,ToB,ToC,and_assoc,or_assoc,or_comm,or_left_comm] using r.dd.pa i hi e
  · intro i hi j hj e
    simp [le,more,need,known,encode,first,toQ,ab,reaches_spec,and_assoc,or_assoc]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?__⟩
    · exact supplied hi hj e r.aa.ep
    · exact supplied hi hj e r.aa.eq
    · exact supplied hi hj e r.aa.er
    · exact supplied hi hj e r.bb.ep
    · exact supplied hi hj e r.bb.eq
    · exact supplied hi hj e r.cc.ep
    · exact supplied hi hj e r.cc.eq
    · simpa [ToA,ToB] using supplied hi hj e r.dd.ep
    · simpa [ToA,ToB] using supplied hi hj e r.dd.eq
    · exact supplied hi hj e r.dd.er
    · exact supplied hi hj e r.bb.ej
    · exact supplied hi hj e r.cc.ej
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.aa.ma i hi
    have e1 := r.dd.mb i hi
    have e2 := r.cc.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.aa.mb i hi
    have e1 := r.bb.ma i hi
    have e2 := r.dd.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.aa.mc i hi
    have e1 := r.bb.mb i hi
    have e2 := r.cc.ma i hi
    have e3 := r.bb.mc i hi
    grind only
  · intro i hi k
    simp [ban,encode,first,toQ] at k
    have e0 := r.dr i hi
    have e1 := r.ds i hi
    have e2 := r.cc.mb i hi
    have e3 := r.dd.ma i hi
    grind only

end RA.Spire
