import RestrictedAddition.DiamondRegions

namespace RA.Diamond
open Pair Gate Grouped

variable {es l k : History} {L : List Nat} {a b c d t : Nat} {V W : Pred}

private theorem direct_cut (lbd : Loose es L b d) (edge : (b,d) ∈ es)
    (nd : ¬path d b es) :
    ∃ k, List.IsPrefix k es ∧ Miss es L b d k ∧ Cargo es L b (Parents k b) (Knows es d) := by
  obtain ⟨k,s,eq⟩ := List.append_of_mem edge
  have link : Link es L b d k := by
    apply contact_link lbd (fresh_asymm lbd.hf (lbd.hi _ edge) edge) eq (.inl rfl)
    intro i hi zone di
    have ne : b ≠ i := fun h => (List.nodup_cons.mp lbd.nd).1
      (List.mem_cons_of_mem _ (h.symm ▸ hi))
    apply area_nosend_loose lbd _ i hi zone
    apply lbd.hc b i hi ne
    rw [eq]
    exact join_path (pathRefl _ k)
      (show path b i ((b,d)::s) from .inr ⟨rfl,pathOfEdge di⟩)
  exact ⟨k,link.pre,link.late nd,cut_cargo lbd.hf eq⟩

/-- Cut b at its virtual contact with c and at its direct transfer to d.
    The middle interval carries the information of the later cut. -/
private theorem separate (lbd : Loose es L b d)
    (lp : List.IsPrefix l es) (mc : Miss es L b c l)
    (ca : Cargo es L b (Parents l b) (Arrive es c V W))
    (kp : List.IsPrefix k es) (md : Miss es L b d k)
    (pass : Cargo es L b (Parents k b) (Knows es d)) :
    ∃ g U S T, Middle es L b c d g U S T V W := by
  classical
  let g := decide (List.IsPrefix l k)
  let I : Pred := fun i => (i,b) ∈ l ∧ (i,b) ∈ k
  let H : Pred := fun i => if g then (i,b) ∉ l ∧ (i,b) ∈ k else (i,b) ∈ l ∧ (i,b) ∉ k
  let N : Pred := fun i => (i,b) ∉ l ∧ (i,b) ∉ k
  let U := Area es L b I
  let S := Area es L b H
  let T := Area es L b N
  let A := Arrive es c V W
  let C : Pred := fun i => path i d es
  let F : Pred := fun i => if g then C i else A i
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix l k
    · have sub : (i,b) ∈ l → (i,b) ∈ k := fun hi => ord.subset hi
      simp [I,H,N,g,ord]
      grind
    · have sub : (i,b) ∈ k → (i,b) ∈ l :=
        fun hi => ((List.prefix_or_prefix_of_prefix lp kp).resolve_left ord).subset hi
      simp [I,H,N,g,ord]
      grind
  have cu : Control es L b I (fun i => C i ∧ A i) := by
    apply control lbd
    intro p hp sel u v eq i hi ip
    exact ⟨pass p hp sel.2 u v eq i hi ip,ca p hp sel.1 u v eq i hi ip⟩
  have cs : Control es L b H F := by
    apply control lbd
    intro p hp sel u v eq i hi ip
    by_cases first : g = true
    · simp only [H,ite_eq_left first] at sel
      rw [show F i = C i by simp [F,first]]
      exact pass p hp sel.2 u v eq i hi ip
    · simp only [H,ite_eq_right first] at sel
      rw [show F i = A i by simp [F,first]]
      exact ca p hp sel.1 u v eq i hi ip
  refine ⟨g,U,S,T,?_,cu.2,cs.2,fun _ hi ext => crosses lbd hi ext,?_,?_,?_⟩
  · intro i hi edge
    rcases parts i with y | y | y
    · exact .inl (cu.1 i hi edge y)
    · exact .inr (.inl (cs.1 i hi edge y))
    · exact .inr (.inr ⟨area_parents hi y edge,pathOfEdge edge⟩)
  · rintro i hi (y|y|y) <;> exact area_nosend_loose lbd _ i hi y
  · rintro i hi (⟨ht,y⟩|y)
    · apply mc i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp only [H,ite_eq_left ht] at sel
      exact sel.1
    · exact mc i hi (area_mono (I:=N) (fun _ s => s.1) y)
  · rintro i hi (⟨hf,y⟩|y)
    · apply md i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp [H,hf] at sel
      exact sel.2
    · exact md i hi (area_mono (I:=N) (fun _ s => s.2) y)

theorem middle (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (bc : Points es L b c)
    (cover : ∀ i ∈ L, Zone es L c i → V i ∨ W i) :
    ∃ g U S T, Middle es L b c d g U S T V W := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lcb := Outer.loose w (a:=c) (b:=b) (by simp) (by simp) (Ne.symm nd.2.1.1)
  have lbd := Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have blocked : ¬path c b es := fun p => ch.cb (cl c (by simp) b (by simp) (Ne.symm nd.2.1.1) p)
  obtain ⟨l,link⟩ := bc
  have ca : Cargo es L b (Parents l b) (Arrive es c V W) := by
    intro p hp sel u v eq i hi ip
    rcases toC lbc lcb link p hp sel u v eq i hi ip with reach | zone
    · exact .inr (.inr reach)
    rcases cover i hi zone with vi | wi
    · exact .inl vi
    · exact .inr (.inl wi)
  obtain ⟨k,kp,md,pass⟩ := direct_cut lbd ch.bd
    (Outer.no_back w cl (a:=b) (b:=d) (by simp) (by simp) ch.bd)
  exact separate lbd link.pre (link.late blocked) ca kp md pass

end RA.Diamond
