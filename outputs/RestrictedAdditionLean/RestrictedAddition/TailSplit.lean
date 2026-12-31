import RestrictedAddition.TailRegions

namespace RA.Tail
open Pair Gate Grouped

variable {es l k s : History} {L : List Nat} {a b c d : Nat} {F G : Pred}

structure Slice (es : History) (L : List Nat) (a b : Nat) (l : History) (F : Pred) : Prop where
  pre : List.IsPrefix l es
  ban : Miss es L a b l
  pass : Cargo es L a (Parents l a) F

theorem actual_cut (ab : Loose es L a b) (eq : es = l ++ (a,b)::s)
    (no : ¬path b a es) : Slice es L a b l (Knows es b) := by
  have edge : (a,b) ∈ es := by rw [eq]; simp
  have ne : a ≠ b := ab.hi _ edge
  have link : Link es L a b l := by
    apply contact_link ab (fresh_asymm ab.hf ne edge) eq (.inl rfl)
    intro z hz area bz
    have az : a ≠ z := fun h =>
      (List.nodup_cons.mp ab.nd).1 (List.mem_cons_of_mem _ (h.symm ▸ hz))
    apply area_nosend_loose ab _ z hz area
    apply ab.hc a z hz az
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge bz⟩)
  exact ⟨link.pre,link.late no,cut_cargo ab.hf eq⟩

theorem Slice.two (e : Slice es L a b l F) (ab : Loose es L a b) :
    Two es L a b F (Gate.Early es L a l) (Late es L a l) := by
  have c := control ab e.pass
  refine ⟨?_,c.2,fun _ hi ext => crosses ab hi ext,?_,e.ban⟩
  · intro i hi edge
    by_cases early : (i,a) ∈ l
    · exact .inl (c.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · rintro i hi (p|p) <;> exact area_nosend_loose ab _ i hi p

abbrev Start (es : History) (L : List Nat) (a : Nat) (l k : History) :=
  Area es L a (fun i => (i,a) ∈ l ∧ (i,a) ∈ k)

abbrev Between (es : History) (L : List Nat) (a : Nat) (l k : History) :=
  Area es L a (fun i => (i,a) ∉ l ∧ (i,a) ∈ k)

theorem cover {i : Nat} (h : Zone es L a i) (k : History) :
    Gate.Early es L a k i ∨ Late es L a k i := by
  obtain ⟨j,r,p,e,hp,_,walk⟩ := h
  by_cases q : (p,a) ∈ k
  · exact .inl ⟨j,r,p,e,hp,q,walk⟩
  · exact .inr ⟨j,r,p,e,hp,q,walk⟩

theorem earlier {i : Nat} (h : Gate.Early es L a k i) (l : History) :
    Start es L a l k i ∨ Between es L a l k i := by
  obtain ⟨j,r,p,e,hp,sel,walk⟩ := h
  by_cases q : (p,a) ∈ l
  · exact .inl ⟨j,r,p,e,hp,⟨q,sel⟩,walk⟩
  · exact .inr ⟨j,r,p,e,hp,⟨q,sel⟩,walk⟩

/-- Truncate the first cut at the second one. The extra exclusion
    makes this valid even if the first contact was actually later. -/
theorem truncate (ab : Loose es L a b) (e : Slice es L a b l F) (g : Slice es L a c k G)
    (ban : Miss es L a b k) :
    Three es L a b c true F G (Start es L a l k) (Between es L a l k) (Late es L a k) := by
  let I : Pred := fun i => (i,a) ∈ l ∧ (i,a) ∈ k
  let J : Pred := fun i => (i,a) ∉ l ∧ (i,a) ∈ k
  have cp : Control es L a I (fun i => F i ∧ G i) := by
    apply control ab
    intro p hp sel u v eq i hi ip
    exact ⟨e.pass p hp sel.1 u v eq i hi ip,g.pass p hp sel.2 u v eq i hi ip⟩
  have cq : Control es L a J G := by
    apply control ab
    intro p hp sel
    exact g.pass p hp sel.2
  refine ⟨?_,cp.2,cq.2,fun _ hi ext => crosses ab hi ext,?_,?_,?_⟩
  · intro i hi edge
    by_cases second : (i,a) ∈ k
    · by_cases first : (i,a) ∈ l
      · exact .inl (cp.1 i hi edge ⟨first,second⟩)
      · exact .inr (.inl (cq.1 i hi edge ⟨first,second⟩))
    · exact .inr (.inr ⟨area_parents hi second edge,pathOfEdge edge⟩)
  · rintro i hi (p|p|p) <;> exact area_nosend_loose ab _ i hi p
  · rintro i hi (⟨_,q⟩|r)
    · exact e.ban i hi (area_mono (I:=J) (fun _ s => s.1) q)
    · exact ban i hi r
  · rintro i hi (⟨bad,_⟩|r)
    · contradiction
    · exact g.ban i hi r

private theorem extend_ban (ban : Miss es L a b l) (sub : l ⊆ k) : Miss es L a b k :=
  fun i hi area => ban i hi (area_mono (I:=fun p => (p,a) ∉ k) (fun _ h m => h (sub m)) area)

theorem three (ab : Loose es L a b) (ac : Loose es L a c)
    (e : Slice es L a b l F) (g : Slice es L a c k G) :
    ∃ f P Q R, Three es L a b c f F G P Q R := by
  rcases List.prefix_or_prefix_of_prefix e.pre g.pre with lk | kl
  · exact ⟨true,_,_,_,truncate ab e g (extend_ban e.ban lk.subset)⟩
  · have h := truncate ac g e (extend_ban g.ban kl.subset)
    refine ⟨false,_,_,_,?_,?_,h.eq,h.er,h.ma,?_,?_⟩
    · intro i hi edge
      rcases h.pa i hi edge with ⟨p,x,y,z⟩|r
      · exact .inl ⟨p,x,z,y⟩
      · exact .inr r
    · intro i hi ext
      obtain ⟨x,y,z⟩ := h.ep i hi ext
      exact ⟨x,z,y⟩
    · simpa using h.mc
    · simpa using h.mb

end RA.Tail
