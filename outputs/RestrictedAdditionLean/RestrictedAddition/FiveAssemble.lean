import RestrictedAddition.FiveDefs

namespace RA.Five
open Pair Grouped Gate

private theorem split_parent {es l : History} {L : List Nat} {a : Nat} {F : Pred}
    (ctrl : Control es L a (Parents l a) F) (i : Nat)
    (hi : i ∈ L) (edge : Parents es a i) :
    (Early es L a l i ∧ path i a es ∧ F i) ∨
      (Late es L a l i ∧ path i a es) := by
  by_cases early : (i,a) ∈ l
  · exact .inl (ctrl.1 i hi edge early)
  · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩

/-- Split the ordinary parents of a and c at their respective cuts.
All ordinary parents of b use its full zone. -/
theorem assemble {es ab bc ca : History} {L : List Nat} {a b c t : Nat} {late : Bool}
    (r : Residue es L a b c t ab bc ca) (e : Link es L a b ab) (f : Link es L c a ca)
    (send : Cargo es L c (Parents ca c)
      (Send late es a b (Early es L a ab) (Late es L a ab) (Zone es L b)))
    (avoid : late = true → NoSend L es b (Late es L c ca))
    (ban : late = true → (b,c) ∉ es) :
    ∃ P Q U W R, Cert es L a b c late P Q U W R := by
  obtain ⟨lab,_,lbc,lcb⟩ := Tour.loose_triple (a:=a) (b:=b) (c:=c) (D:=[])
    r.setup (List.Perm.refl _)
  have lba : Loose es L b a :=
    ⟨lab.hi,lab.hf,(List.Perm.swap b a L).nodup lab.nd,lab.ho,lab.hc⟩
  have cp := control lab (toC lab lba e)
  have cw := control lcb send
  refine ⟨Early es L a ab,Late es L a ab,Zone es L b,Early es L c ca,Late es L c ca,
    split_parent cp,?_,split_parent cw,cp.2,fun _ => crosses lab,fun _ => crosses lbc,
    cw.2,fun _ => crosses lcb,?_,?_,?_,ban⟩
  · intro i hi edge
    exact ⟨area_parents hi trivial edge,pathOfEdge edge⟩
  · intro i hi h
    rcases h with p | q | z
    · exact area_nosend_loose lab _ i hi p
    · exact area_nosend_loose lab _ i hi q
    · exact f.late r.ac i hi z
  · intro i hi h
    rcases h with q | u | ⟨hl,z⟩
    · exact e.late r.ba i hi q
    · exact area_nosend_loose lbc _ i hi u
    · exact avoid hl i hi z
  · intro i hi h
    rcases h with w | z
    · exact area_nosend_loose lcb _ i hi w
    · exact area_nosend_loose lcb _ i hi z

end RA.Five

