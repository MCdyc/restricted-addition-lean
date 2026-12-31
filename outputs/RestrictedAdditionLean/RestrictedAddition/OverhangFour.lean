import RestrictedAddition.OverhangRegions

namespace RA.Overhang
open Pair Gate Grouped Tail Spire

/-- The extra cut divides A's first group. Its earlier members
inherit the downstream target and its later members exclude the
selected endpoint, while the original two cuts remain in force. -/
theorem four {es l k v : History} {L : List Nat} {a b c d : Nat}
    {V X : Pred} {e : Bool} (ab : Loose es L a b)
    (cutB : Slice es L a b l (Knows es b)) (cutC : Slice es L a c k (Knows es c))
    (mb : Miss es L a b k)
    (extra : Extra es L a (if e then c else d) (fun p => (p,a) ∈ l ∧ (p,a) ∈ k)
      (Forward es c d e V X) v) :
    ∃ P J, Four es L a b c d e V X P J (Between es L a l k) (Late es L a k) := by
  let I : Pred := fun p => (p,a) ∈ l ∧ (p,a) ∈ k
  let A : Pred := fun p => I p ∧ (p,a) ∈ v
  let B : Pred := fun p => I p ∧ (p,a) ∉ v
  have cp : Control es L a A (fun i => path i b es ∧ path i c es ∧ Forward es c d e V X i) := by
    apply control ab
    intro p hp sel u r eq i hi ip
    exact ⟨cutB.pass p hp sel.1.1 u r eq i hi ip,cutC.pass p hp sel.1.2 u r eq i hi ip,
      extra.pass p hp sel u r eq i hi ip⟩
  have cj : Control es L a B (fun i => path i b es ∧ path i c es) := by
    apply control ab
    intro p hp sel u r eq i hi ip
    exact ⟨cutB.pass p hp sel.1.1 u r eq i hi ip,cutC.pass p hp sel.1.2 u r eq i hi ip⟩
  have cq : Control es L a (fun p => (p,a) ∉ l ∧ (p,a) ∈ k) (Knows es c) :=
    control ab (fun p hp sel => cutC.pass p hp sel.2)
  have q := Tail.truncate ab cutB cutC mb
  refine ⟨Area es L a A,Area es L a B,?_,cp.2,cj.2,q.eq,q.er,?_,?_,?_,?_⟩
  · intro i hi edge
    by_cases after : (i,a) ∈ k
    · by_cases before : (i,a) ∈ l
      · by_cases through : (i,a) ∈ v
        · exact .inl (cp.1 i hi edge ⟨⟨before,after⟩,through⟩)
        · exact .inr (.inl (cj.1 i hi edge ⟨⟨before,after⟩,through⟩))
      · exact .inr (.inr (.inl (cq.1 i hi edge ⟨before,after⟩)))
    · exact .inr (.inr (.inr ⟨area_parents hi after edge,pathOfEdge edge⟩))
  · rintro i hi (h|h|h|h) <;> exact area_nosend_loose ab _ i hi h
  · rintro i hi (m|n)
    · exact q.mb i hi (.inl ⟨rfl,m⟩)
    · exact q.mb i hi (.inr n)
  · rintro i hi (⟨ht,j⟩|r)
    · have eq : (if e then c else d) = c := by simp [ht]
      rw [← eq]
      exact extra.ban i hi j
    · exact cutC.ban i hi r
  · intro hf
    simpa [hf] using extra.ban

end RA.Overhang
