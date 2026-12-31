import RestrictedAddition.FanRegions

namespace RA.Fan
open Pair Gate Grouped

variable {es l k : History} {L : List Nat} {a b c d t : Nat}
    {f z : Bool} {P Q : Pred}

/-- Both cuts are prefixes of the same history. Parents before both
    cuts carry both conclusions, parents between the cuts carry the
    later one, and each late cone excludes a return. -/
private theorem separate (ldc : Loose es L d c)
    (da : ToA es L a b c d f z P Q l)
    (kp : List.IsPrefix k es) (mc : Miss es L d c k)
    (pass : Cargo es L d (Parents k d) (fun i => Zone es L c i ∨ path i c es)) :
    ∃ h W X Y, Double es L a b c d f h z P Q (Zone es L c) W X Y := by
  classical
  let h := decide (List.IsPrefix l k)
  let I : Pred := fun i => (i,d) ∈ l ∧ (i,d) ∈ k
  let H : Pred := fun i => if h then (i,d) ∉ l ∧ (i,d) ∈ k else (i,d) ∈ l ∧ (i,d) ∉ k
  let N : Pred := fun i => (i,d) ∉ l ∧ (i,d) ∉ k
  let W := Area es L d I
  let X := Area es L d H
  let Y := Area es L d N
  let A := Inner.Arrive es a b c f z P Q
  let C : Pred := fun i => Zone es L c i ∨ path i c es
  let T : Pred := fun i => if h then C i else A i
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix l k
    · have sub : (i,d) ∈ l → (i,d) ∈ k := fun hi => ord.subset hi
      simp [I,H,N,h,ord]
      grind
    · have sub : (i,d) ∈ k → (i,d) ∈ l :=
        fun hi => ((List.prefix_or_prefix_of_prefix da.pre kp).resolve_left ord).subset hi
      simp [I,H,N,h,ord]
      grind
  have cw : Control es L d I (fun i => C i ∧ A i) := by
    apply control ldc
    intro p hp sel u v eq i hi ip
    exact ⟨pass p hp sel.2 u v eq i hi ip,da.pass p hp sel.1 u v eq i hi ip⟩
  have cx : Control es L d H T := by
    apply control ldc
    intro p hp sel u v eq i hi ip
    by_cases first : h = true
    · simp only [H,ite_eq_left first] at sel
      rw [show T i = C i by simp [T,first]]
      exact pass p hp sel.2 u v eq i hi ip
    · simp only [H,ite_eq_right first] at sel
      rw [show T i = A i by simp [T,first]]
      exact da.pass p hp sel.1 u v eq i hi ip
  refine ⟨h,W,X,Y,?_,cw.2,cx.2,fun _ hi ext => crosses ldc hi ext,?_,?_,?_⟩
  · intro i hi edge
    rcases parts i with y | y | y
    · exact .inl (cw.1 i hi edge y)
    · exact .inr (.inl (cx.1 i hi edge y))
    · exact .inr (.inr ⟨area_parents hi y edge,pathOfEdge edge⟩)
  · rintro i hi (y|y|y) <;> exact area_nosend_loose ldc _ i hi y
  · rintro i hi (⟨ht,y⟩|y)
    · apply da.late i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp only [H,ite_eq_left ht] at sel
      exact sel.1
    · exact da.late i hi (area_mono (I:=N) (fun _ s => s.1) y)
  · rintro i hi (⟨hf,y⟩|y)
    · apply mc i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp [H,hf] at sel
      exact sel.2
    · exact mc i hi (area_mono (I:=N) (fun _ s => s.2) y)

theorem relay (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (da : ToA es L a b c d f z P Q l) (dc : Points es L d c) :
    ∃ h V W X Y, Inner.EndCone es L c V ∧ Double es L a b c d f h z P Q V W X Y := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have ldc := Outer.loose w (a:=d) (b:=c) (by simp) (by simp) (Ne.symm nd.2.2)
  have blocked : ¬path c d es := fun p => ch.cd (cl c (by simp) d (by simp) nd.2.2 p)
  obtain ⟨k,link⟩ := dc
  have pass : Cargo es L d (Parents k d) (fun i => Zone es L c i ∨ path i c es) := by
    intro p hp sel u v eq i hi ip
    exact Or.symm (toC ldc lcd link p hp sel u v eq i hi ip)
  obtain ⟨h,W,X,Y,s⟩ := separate ldc da link.pre (link.late blocked) pass
  refine ⟨h,Zone es L c,W,X,Y,?_,s⟩
  exact ⟨fun _ hi e => ⟨area_parents hi trivial e,pathOfEdge e⟩,
    fun _ hi ext => crosses lcd hi ext,area_nosend_loose lcd _⟩

end RA.Fan
