import RestrictedAddition.BasinRegions

namespace RA.Basin
open Pair Gate Grouped

/-- Split the inputs of b at its transfer to a and the cut k.
    The last two claims keep track of the regions at k even if one
    point lies in several different input cones. -/
theorem split {es k : History} {L : List Nat} {a b c : Nat} {F : Pred}
    (ba : Loose es L b a) (ab : ¬path a b es) (edge : (b,a) ∈ es)
    (pre : List.IsPrefix k es) (miss : Miss es L b c k)
    (pass : Cargo es L b (Parents k b) F) :
    ∃ f Q R U, Trio es L b a c f F Q R U ∧
      (∀ i ∈ L, Gate.Early es L b k i → Q i ∨ (f = true ∧ R i)) ∧
      (∀ i ∈ L, Gate.Late es L b k i ↔ (f = false ∧ R i) ∨ U i) := by
  obtain ⟨l,s,cut⟩ := List.append_of_mem edge
  have time : AtTime es L b a l := ⟨a,s,cut,.inl rfl⟩
  have link := time.link ba (fun e => ab (pathOfEdge e))
  have lp := link.pre
  have ma := link.late ab
  have ca := cut_cargo (L:=L) ba.hf cut
  classical
  let f := decide (List.IsPrefix l k)
  let I : Pred := fun i => (i,b) ∈ l ∧ (i,b) ∈ k
  let H : Pred := fun i => if f then (i,b) ∉ l ∧ (i,b) ∈ k else (i,b) ∈ l ∧ (i,b) ∉ k
  let N : Pred := fun i => (i,b) ∉ l ∧ (i,b) ∉ k
  let Q := Area es L b I
  let R := Area es L b H
  let U := Area es L b N
  let A := Knows es a
  let C := F
  let G : Pred := fun i => if f then C i else A i
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix l k
    · have sub : (i,b) ∈ l → (i,b) ∈ k := fun hi => ord.subset hi
      simp [I,H,N,f,ord]
      grind
    · have sub : (i,b) ∈ k → (i,b) ∈ l :=
        fun hi => ((List.prefix_or_prefix_of_prefix lp pre).resolve_left ord).subset hi
      simp [I,H,N,f,ord]
      grind
  have cq : Control es L b I (fun i => A i ∧ C i) := by
    apply control ba
    intro p hp sel u v eq i hi ip
    exact ⟨ca p hp sel.1 u v eq i hi ip,pass p hp sel.2 u v eq i hi ip⟩
  have cr : Control es L b H G := by
    apply control ba
    intro p hp sel u v eq i hi ip
    by_cases first : f = true
    · simp only [H,ite_eq_left first] at sel
      rw [show G i = C i by simp [G,first]]
      exact pass p hp sel.2 u v eq i hi ip
    · simp only [H,ite_eq_right first] at sel
      rw [show G i = A i by simp [G,first]]
      exact ca p hp sel.1 u v eq i hi ip
  refine ⟨f,Q,R,U,⟨?_,cq.2,cr.2,fun _ hi ext => crosses ba hi ext,?_,?_,?_⟩,?_,?_⟩
  · intro i hi edge
    rcases parts i with y | y | y
    · exact .inl (cq.1 i hi edge y)
    · exact .inr (.inl (cr.1 i hi edge y))
    · exact .inr (.inr ⟨area_parents hi y edge,pathOfEdge edge⟩)
  · rintro i hi (y|y|y) <;> exact area_nosend_loose ba _ i hi y
  · rintro i hi (⟨ht,y⟩|y)
    · apply ma i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp only [H,ite_eq_left ht] at sel
      exact sel.1
    · exact ma i hi (area_mono (I:=N) (fun _ s => s.1) y)
  · rintro i hi (⟨hf,y⟩|y)
    · apply miss i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp [H,hf] at sel
      exact sel.2
    · exact miss i hi (area_mono (I:=N) (fun _ s => s.2) y)

  · rintro i _ ⟨u,v,p,e,hp,pk,walk⟩
    change (p,b) ∈ k at pk
    rcases parts p with keep|keep|keep
    · exact .inl ⟨u,v,p,e,hp,keep,walk⟩
    · have ft : f = true := by
        by_cases hn : f = true
        · exact hn
        simp only [H,ite_eq_right hn] at keep
        exact (keep.2 pk).elim
      exact .inr ⟨ft,u,v,p,e,hp,keep,walk⟩
    · exact (keep.2 pk).elim
  · intro i _
    constructor
    · rintro ⟨u,v,p,e,hp,pk,walk⟩
      rcases parts p with keep|keep|keep
      · exact (pk keep.2).elim
      · have ff : f = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [H,ite_eq_left ht] at keep
          exact pk keep.2
        exact .inl ⟨ff,u,v,p,e,hp,keep,walk⟩
      · exact .inr ⟨u,v,p,e,hp,keep,walk⟩
    · rintro (⟨hf,y⟩|y)
      · refine area_mono (I:=H) ?_ y
        intro j sel
        simp [H,hf] at sel
        exact sel.2
      · exact area_mono (I:=N) (fun _ s => s.2) y

end RA.Basin
