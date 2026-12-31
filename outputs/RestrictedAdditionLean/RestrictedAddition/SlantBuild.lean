import RestrictedAddition.SlantRegions

namespace RA.Slant
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat}

/-- The actual transfer to c and the cut for d are comparable prefixes.
    Ordinary inputs before both therefore carry information to both targets. -/
private theorem second (bc : Loose es L b c) (bd : Loose es L b d)
    (db : Loose es L d b) (edge : (b,c) ∈ es)
    (nc : ¬path c b es) (nd : ¬path d b es) (yes : Points es L b d) :
    ∃ g U S T, Second es L b c d g U S T (Zone es L d) := by
  classical
  obtain ⟨l,s,eq⟩ := List.append_of_mem edge
  have atc : AtTime es L b c l := ⟨c,s,eq,.inl rfl⟩
  have lc := atc.link bc (fun e => nc (pathOfEdge e))
  have sendc : Cargo es L b (Parents l b) (Knows es c) := cut_cargo bc.hf eq
  obtain ⟨k,ld⟩ := yes
  let Y : Pred := fun i => Zone es L d i ∨ path i d es
  have sendd : Cargo es L b (Parents k b) Y := by
    intro p hp sel u v e i hi ip
    exact Or.symm (toC bd db ld p hp sel u v e i hi ip)
  let g := decide (List.IsPrefix l k)
  let I : Pred := fun i => (i,b) ∈ l ∧ (i,b) ∈ k
  let H : Pred := fun i => if g then (i,b) ∉ l ∧ (i,b) ∈ k else (i,b) ∈ l ∧ (i,b) ∉ k
  let N : Pred := fun i => (i,b) ∉ l ∧ (i,b) ∉ k
  let U := Area es L b I
  let S := Area es L b H
  let T := Area es L b N
  let Z : Pred := fun i => if g then Y i else path i c es
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix l k
    · have sub : (i,b) ∈ l → (i,b) ∈ k := fun e => ord.subset e
      simp [I,H,N,g,ord]
      grind
    · have sub : (i,b) ∈ k → (i,b) ∈ l :=
        fun e => ((List.prefix_or_prefix_of_prefix lc.pre ld.pre).resolve_left ord).subset e
      simp [I,H,N,g,ord]
      grind
  have cu : Control es L b I (fun i => path i c es ∧ Y i) := by
    apply control bc
    intro p hp sel u v e i hi ip
    exact ⟨sendc p hp sel.1 u v e i hi ip,sendd p hp sel.2 u v e i hi ip⟩
  have cs : Control es L b H Z := by
    apply control bc
    intro p hp sel u v e i hi ip
    by_cases early : g = true
    · simp only [H,ite_eq_left early] at sel
      rw [show Z i = Y i by simp [Z,early]]
      exact sendd p hp sel.2 u v e i hi ip
    · simp only [H,ite_eq_right early] at sel
      rw [show Z i = path i c es by simp [Z,early]]
      exact sendc p hp sel.1 u v e i hi ip
  refine ⟨g,U,S,T,?_,cu.2,cs.2,fun _ hi ext => crosses bc hi ext,?_,?_,?_⟩
  · intro i hi e
    rcases parts i with h | h | h
    · exact .inl (cu.1 i hi e h)
    · exact .inr (.inl (cs.1 i hi e h))
    · exact .inr (.inr ⟨area_parents hi h e,pathOfEdge e⟩)
  · rintro i hi (y|y|y) <;> exact area_nosend_loose bc _ i hi y
  · rintro i hi (⟨ht,y⟩|y)
    · apply lc.late nc i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp only [H,ite_eq_left ht] at sel
      exact sel.1
    · exact lc.late nc i hi (area_mono (I:=N) (fun _ s => s.1) y)
  · rintro i hi (⟨hf,y⟩|y)
    · apply ld.late nd i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp [H,hf] at sel
      exact sel.2
    · exact ld.late nd i hi (area_mono (I:=N) (fun _ s => s.2) y)

theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Cross.Shape es a b c d) (rev : ¬Points es L a c) (yes : Points es L b d) :
    ∃ f g h z P Q R U S T V W X Y,
      Outer.Trio es L a b d f P Q R ∧
      NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i) ∧
      Second es L b c d g U S T Y ∧
      Inner.Third es L a b c d f h z P Q V W X ∧ Inner.EndCone es L d Y := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lac := Outer.loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1
  have lad := Outer.loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lbd := Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have ldb := Outer.loose w (a:=d) (b:=b) (by simp) (by simp) (Ne.symm nd.2.1.2)
  have dd : Inner.EndCone es L d (Zone es L d) :=
    ⟨fun _ hi e => ⟨area_parents hi trivial e,pathOfEdge e⟩,
     fun _ hi ext => crosses ldb hi ext,area_nosend_loose ldb _⟩
  obtain ⟨f,P,Q,R,aa,no,all⟩ := Inner.first_of_edges lab lac lad
    ch.ab ch.ad ch.bc ch.ac ch.ca nd.2.1.2 cl
  obtain ⟨g,U,S,T,bb⟩ := second lbc lbd ldb ch.bc
    (Outer.no_back w cl (a:=b) (b:=c) (by simp) (by simp) ch.bc)
    (fun p => ch.db (cl d (by simp) b (by simp) (Ne.symm nd.2.1.2) p)) yes
  obtain ⟨h,z,V,W,X,cc⟩ := Inner.third_of_edges lac lcd ch.ac ch.ca ch.cd cl
    (Outer.no_back w cl (a:=c) (b:=d) (by simp) (by simp) ch.cd) aa no all rev
  exact ⟨f,g,h,z,P,Q,R,U,S,T,V,W,X,_,aa,no,bb,cc,dd⟩

end RA.Slant

