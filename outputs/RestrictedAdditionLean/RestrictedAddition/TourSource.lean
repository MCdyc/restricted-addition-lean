import RestrictedAddition.TourDefs

namespace RA.Tour
open Pair Grouped

variable {es l s : History} {L : List Nat} {a b c : Nat}

/-- If b sends into a cone rooted after a → b, then b already reached
the root before its transfer to a. A later contact would carry a. -/
private theorem return_edge {I : Pred} {i : Nat}
    (base : Loose es L a b) (eq : es = l ++ (a,b)::s)
    (after : ∀ p ∈ L, I p → (p,a) ∈ s)
    (hi : i ∈ L) (area : Area es L a I i) (bi : (b,i) ∈ es) :
    ∃ u v p, es = u ++ (p,a)::v ∧ I p ∧ (b,p) ∈ u := by
  obtain ⟨u,v,p,e,pl,hp,back⟩ := area
  have nb := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).1
  rcases boundary base e pl back hi bi (fun h => nb (back_mem pl h)) with
    bp | ⟨z,hz,bz,send⟩
  · exact ⟨u,v,p,e,hp,bp⟩
  · have fl : fresh (l ++ (a,b)::s) := eq ▸ base.hf
    have ab : a ≠ b := base.hi (a,b) (by rw [eq]; simp)
    have cut : (p,a) ∈ (a,b)::s := List.mem_cons_of_mem _ (after p pl hp)
    have late := later_suffix fl (eq.symm.trans e) cut send
    have h : (b,z) ∈ s := (List.mem_cons.mp late).resolve_left (by simp [ab.symm])
    have ne : a ≠ z := fun he =>
      (List.nodup_cons.mp base.nd).1 (List.mem_cons_of_mem _ (he.symm ▸ hz))
    exfalso
    apply area_nosend_loose base I z hz ⟨u,v,p,e,pl,hp,bz⟩
    apply base.hc a z hz ne
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge h⟩)

private theorem before_transfer {u v : History} {p i : Nat}
    (hf : fresh es) (eq : es = l ++ (a,b)::s)
    (e : es = u ++ (p,a)::v) (pa : (p,a) ∈ l) (ip : (i,p) ∈ u) :
    path i a l := by
  have fl : fresh (l ++ (a,b)::s) := eq ▸ hf
  have sub := earlier_prefix fl (eq.symm.trans e) pa
  exact pathMono sub (join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self))

private theorem no_return {I : Pred}
    (base : Loose es L a b) (eq : es = l ++ (a,b)::s)
    (after : ∀ p ∈ L, I p → (p,a) ∈ s) (hn : ¬path b a es) :
    NoSend L es b (Area es L a I) := by
  intro i hi area bi
  obtain ⟨u,v,p,e,_,bp⟩ := return_edge base eq after hi area bi
  apply hn
  rw [e]
  exact join_path (pathOfEdge bp) (pathOfEdge List.mem_cons_self)

/-- The two transfers of a split its ordinary inputs into three time
intervals. A return from b through the middle interval also reaches c. -/
theorem split_source (ab : Loose es L a b) (ac : Loose es L a c)
    (eq : es = l ++ (a,b)::s) (late : (a,c) ∈ s) :
    ∃ P Q R : Pred,
      (∀ i ∈ L, Parents es a i →
        (P i ∧ path i a es ∧ path i b es ∧ path i c es) ∨
        (Q i ∧ path i a es ∧ path i c es) ∨ (R i ∧ path i a es)) ∧
      (∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es) ∧
      (∀ i ∈ L, Ext L es Q i → path i a es ∧ path i c es) ∧
      (∀ i ∈ L, Ext L es R i → path i a es) ∧
      NoSend L es a (fun i => P i ∨ Q i ∨ R i) ∧
      ((¬path b a es ∨ ¬path b c es) → NoSend L es b Q) ∧
      (¬path b a es → NoSend L es b R) ∧ (¬path c a es → NoSend L es c R) := by
  obtain ⟨u,v,esplit⟩ := List.append_of_mem late
  let w := l ++ (a,b)::u
  let P := Area es L a (Parents l a)
  let Q := Area es L a (Parents u a)
  let R := Area es L a (Parents v a)
  have eqc : es = w ++ (a,c)::v := by rw [eq,esplit]; simp [w]
  have nab : a ≠ b := ab.hi (a,b) (by rw [eq]; simp)
  have nac : a ≠ c := ac.hi (a,c) (by rw [eqc]; simp)
  have mid {i : Nat} (h : path i a w) : path i a es ∧ path i c es := by
    rw [eqc]
    exact ⟨join_path h (pathRefl _ _),join_path h (pathOfEdge List.mem_cons_self)⟩
  have first {i : Nat} (h : path i a l) :
      path i a es ∧ path i b es ∧ path i c es := by
    rw [eq]
    exact ⟨join_path h (pathRefl _ _),join_path h (pathOfEdge List.mem_cons_self),
      join_path h (pathOfEdge (List.mem_cons_of_mem _ late))⟩
  have us : u ⊆ s := fun _ h => by rw [esplit]; exact List.mem_append.mpr (.inl h)
  have vs : v ⊆ s := fun _ h => by
    rw [esplit]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  have uw : u.Sublist w := (List.Sublist.cons (a,b) (List.Sublist.refl u)).trans
    (List.sublist_append_right _ _)
  refine ⟨P,Q,R,?_,?_,?_,?_,?_,?_,
    no_return ab eq (fun _ _ h => vs h),no_return ac eqc (fun _ _ h => h)⟩
  · intro i hi e
    have whereIn : (i,a) ∈ l ∨ (i,a) ∈ u ∨ (i,a) ∈ v := by
      simpa [Parents,eq,esplit,nab,nac] using e
    rcases whereIn with h | h | h
    · exact .inl ⟨area_parents hi h e,first (pathOfEdge h)⟩
    · exact .inr (.inl ⟨area_parents hi h e,mid (pathMono uw (pathOfEdge h))⟩)
    · exact .inr (.inr ⟨area_parents hi h e,pathOfEdge e⟩)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,pa,ip⟩ := area_ext_loose ab hi ext
    exact first (before_transfer ab.hf eq e pa ip)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,pa,ip⟩ := area_ext_loose ab hi ext
    exact mid (before_transfer ab.hf eqc e (uw.subset pa) ip)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,_,ip⟩ := area_ext_loose ab hi ext
    rw [e]
    exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
  · rintro i hi (h|h|h) <;> exact area_nosend_loose ab _ i hi h
  · intro hn i hi hq bi
    obtain ⟨_,_,_,e,pa,bp⟩ := return_edge ab eq (fun _ _ h => us h) hi hq bi
    have paths := mid (before_transfer ab.hf eqc e (uw.subset pa) bp)
    exact hn.elim (fun h => h paths.1) (fun h => h paths.2)

/-- The ordered triple can be embedded in a larger set of exceptions.
The ordinary rows and the temporal paths still use the full history. -/
theorem loose_triple {R D : List Nat} {t : Nat}
    (w : Setup es L R t) (p : (D++[a,b,c]).Perm R) :
    Loose es L a b ∧ Loose es L a c ∧ Loose es L b c ∧ Loose es L c b := by
  have nd : (a::b::c::L).Nodup :=
    ((List.sublist_append_right D [a,b,c]).append_right L).nodup
      ((p.append_right L).symm.nodup w.nd)
  have ab : Loose es L a b :=
    ⟨fun _ h => (w.hi _ h).2.2,w.hf,
      ((List.sublist_cons_self c L).cons_cons b |>.cons_cons a).nodup nd,w.ho,w.hc⟩
  have ac : Loose es L a c :=
    ⟨ab.hi,w.hf,((List.sublist_cons_self b (c::L)).cons_cons a).nodup nd,w.ho,w.hc⟩
  have bc : Loose es L b c := ⟨ab.hi,w.hf,(List.nodup_cons.mp nd).2,w.ho,w.hc⟩
  exact ⟨ab,ac,bc,ab.hi,w.hf,(List.Perm.swap c b L).nodup bc.nd,w.ho,w.hc⟩

theorem split_source_outside {R D : List Nat} {t : Nat}
    (w : Setup es L R t) (p : (D++[a,b,c]).Perm R)
    (eq : es = l ++ (a,b)::s) (late : (a,c) ∈ s) :
    ∃ P Q R : Pred,
      (∀ i ∈ L, Parents es a i →
        (P i ∧ path i a es ∧ path i b es ∧ path i c es) ∨
        (Q i ∧ path i a es ∧ path i c es) ∨ (R i ∧ path i a es)) ∧
      (∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es) ∧
      (∀ i ∈ L, Ext L es Q i → path i a es ∧ path i c es) ∧
      (∀ i ∈ L, Ext L es R i → path i a es) ∧
      NoSend L es a (fun i => P i ∨ Q i ∨ R i) ∧
      ((¬path b a es ∨ ¬path b c es) → NoSend L es b Q) ∧
      (¬path b a es → NoSend L es b R) ∧ (¬path c a es → NoSend L es c R) := by
  obtain ⟨ab,ac,_⟩ := loose_triple w p
  exact split_source ab ac eq late

end RA.Tour
