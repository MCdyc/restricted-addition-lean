import RestrictedAddition.SpireFirst

namespace RA.Spire
open Pair Gate Grouped Tail

variable {es l k v s : History} {L : List Nat} {a b c d : Nat}
  {I Q R F : Pred}

theorem four (ab : Loose es L a b)
    (r : Initial es L a b c d true false I Q R) (e : Extra es L a c I F l) :
    Four es L a b c F (Top es L a I l) (Rest es L a I l) Q R := by
  let U : Pred := fun i => I i ∧ (i,a) ∈ l
  let J : Pred := fun i => I i ∧ (i,a) ∉ l
  have cp : Control es L a U (fun i => path i b es ∧ path i c es ∧ F i) := by
    apply control ab
    intro p hp sel u v eq i hi ip
    have m := r.pass p hp sel.1 u v eq i hi ip
    exact ⟨m.1,m.2,e.pass p hp sel u v eq i hi ip⟩
  have cq : Control es L a J (fun i => path i b es ∧ path i c es) := by
    apply control ab
    intro p hp sel
    exact r.pass p hp sel.1
  refine ⟨?_,cp.2,cq.2,r.aa.eq,r.aa.er,?_,?_,?_⟩
  · intro i hi edge
    by_cases prior : I i
    · by_cases x : (i,a) ∈ l
      · exact .inl (cp.1 i hi edge ⟨prior,x⟩)
      · exact .inr (.inl (cq.1 i hi edge ⟨prior,x⟩))
    · exact .inr (.inr (r.front i hi edge prior))
  · rintro i hi (p|p|p)
    · exact area_nosend_loose ab _ i hi p
    · exact area_nosend_loose ab _ i hi p
    · exact r.aa.ma i hi (.inr p)
  · simpa using r.aa.mb
  · rintro i hi (p|p)
    · exact e.ban i hi p
    · exact r.aa.mc i hi (.inr p)

theorem to_b_split
    (e : Slice es L d b v (fun i => Gate.Early es L b k i ∨ (path i b es ∧ path i c es)))
    (l : History) :
    Slice es L d b v (ToB es b c (Top es L b (Parents k b) l) (Rest es L b (Parents k b) l)) := by
  refine ⟨e.pre,e.ban,?_⟩
  intro p hp sel u r cut i hi ip
  rcases e.pass p hp sel u r cut i hi ip with z|m
  · exact (part z l).elim Or.inl (fun x => Or.inr (Or.inl x))
  · exact Or.inr (Or.inr m)

theorem to_c_split
    (e : Extra es L b c I (fun i => Gate.Early es L c k i ∨ (path i c es ∧ path i d es)) v)
    (l : History) :
    Extra es L b c I (ToC es c d (Top es L c (Parents k c) l)
      (Rest es L c (Parents k c) l)) v := by
  refine ⟨?_,e.ban⟩
  intro p hp sel u r cut i hi ip
  rcases e.pass p hp sel u r cut i hi ip with z|m
  · exact (part z l).elim Or.inl (fun x => Or.inr (Or.inl x))
  · exact Or.inr (Or.inr m)

end RA.Spire
