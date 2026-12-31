import RestrictedAddition.Covered

namespace RA.Gate
open Pair Grouped
variable {es l : History} {L R : List Nat} {a b c t : Nat}

theorem pair_cut (base : Loose es L a b) (e : Link es L a b l)
    (n : ¬path b a es) :
    ∃ P Q U E D, Cut es L a b P Q U E D ∧ NoSend L es b Q := by
  have rev : Loose es L b a :=
    ⟨base.hi,base.hf,(List.Perm.swap b a L).nodup base.nd,base.ho,base.hc⟩
  have cp := control base (toC base rev e)
  let E : Pred := fun i => Parents es a i ∧ Parents l a i
  let D : Pred := fun i => Parents es a i ∧ ¬Parents l a i
  refine ⟨Early es L a l, Late es L a l, Zone es L b, E,D,?_,e.late n⟩
  refine ⟨e.rev,?_,?_,?_,?_,area_nosend_loose base _,area_nosend_loose base _,
    area_nosend_loose rev _,.inl (e.late n),?_,?_,?_⟩
  · intro i _
    unfold E D
    grind
  · intro i hi h
    obtain ⟨hp,_,k⟩ := cp.1 i hi h.1 h.2
    exact ⟨hp,Or.symm k⟩
  · exact fun i hi h => area_parents hi h.2 h.1
  · exact fun i hi p => area_parents hi trivial p
  · intro i hi h
    obtain ⟨a1,k⟩ := cp.2 i hi h
    exact ⟨a1,Or.symm k⟩
  · exact fun i hi h => crosses base hi h
  · exact fun i hi h => crosses rev hi h

/-- The indirect-only transfer points in the direction of a strict cut. -/
def Along (es : History) (L R : List Nat) : Prop :=
  ∃ a b c, [a,b,c].Perm R ∧ hidden es a b ∧ Arrow es L a b ∧ ¬path b a es

end RA.Gate
