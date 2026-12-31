import RestrictedAddition.OuterRegions

namespace RA.Outer
open Pair Grouped Gate

variable {es l s : History} {L : List Nat} {a b c d : Nat}

/-- A contact with a late cone can be moved to the suffix. Any label
    necessarily carried by that contact must be allowed into the cone. -/
private theorem late_block {I : Pred} {x : Nat}
    (base : Loose es L a d) (hn : ¬path d a es) (e : es = l ++ s)
    (after : ∀ p, I p → (p,a) ∈ s)
    (away : x ∉ L) (carry : ∀ z ∈ L, (d,z) ∈ s → path x z es)
    (block : NoSend L es x (Area es L a I)) : NoSend L es d (Area es L a I) := by
  intro i hi ai di
  obtain ⟨u,v,p,ep,_,hp,z,hz,az,dz⟩ := area_cross_loose base hn hi ai di
  have fl : fresh (l ++ s) := e ▸ base.hf
  have late := later_suffix fl (e.symm.trans ep) (after _ hp) dz
  exact block z hz az (base.hc x z hz (fun ne => away (ne.symm ▸ hz)) (carry z hz late))

private theorem no_return {I : Pred} (ab : Loose es L a b)
    (e : es = l ++ (a,b)::s) (hn : ¬path b a es)
    (after : ∀ p, I p → (p,a) ∈ s) : NoSend L es b (Area es L a I) := by
  have away : a ∉ L := fun h => (List.nodup_cons.mp ab.nd).1 (List.mem_cons_of_mem _ h)
  have ne : a ≠ b := ab.hi (a,b) (by rw [e]; simp)
  apply late_block ab hn e (fun p h => List.mem_cons_of_mem _ (after p h)) away _
    (area_nosend_loose ab I)
  intro z _ bz
  have late := (List.mem_cons.mp bz).resolve_left (by simp [ne.symm])
  rw [e]
  exact join_path (pathRefl _ l)
    (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge late⟩)

private theorem before_transfer {u v : History} {p i : Nat}
    (hf : fresh es) (eq : es = l ++ (a,b)::s)
    (e : es = u ++ (p,a)::v) (pa : (p,a) ∈ l) (ip : (i,p) ∈ u) :
    path i a l := by
  have fl : fresh (l ++ (a,b)::s) := eq ▸ hf
  have sub := earlier_prefix fl (eq.symm.trans e) pa
  exact pathMono sub (join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self))

/-- The first transfer a → b follows b → d, since a cannot reach d.
    A contact from d after this cut would force the forbidden b contact. -/
private theorem ordered (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (eq : es = l ++ (a,b)::s) (late : (a,c) ∈ s) (bd : (b,d) ∈ es)
    (nba : ¬path b a es) (nca : ¬path c a es) (nda : ¬path d a es) (nad : ¬path a d es) :
    ∃ P Q R, Trio es L a b c true P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  obtain ⟨u,v,esplit⟩ := List.append_of_mem late
  let w := l ++ (a,b)::u
  let P := Area es L a (Parents l a)
  let Q := Area es L a (Parents u a)
  let R := Area es L a (Parents v a)
  have eqc : es = w ++ (a,c)::v := by rw [eq,esplit]; simp [w]
  have nab : a ≠ b := ab.hi (a,b) (by rw [eq]; simp)
  have nac : a ≠ c := ac.hi (a,c) (by rw [eqc]; simp)
  have before : (b,d) ∈ l := by
    rw [eq] at bd
    apply (List.mem_append.mp bd).resolve_right
    intro late'
    have h := (List.mem_cons.mp late').resolve_left (by simp [nab.symm])
    apply nad
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a d ((a,b)::s) from .inr ⟨rfl,pathOfEdge h⟩)
  have forbid {I : Pred} (after : ∀ p, I p → (p,a) ∈ s) :
      NoSend L es b (Area es L a I) ∧ NoSend L es d (Area es L a I) := by
    have ban := no_return ab eq nba after
    have away := (List.nodup_cons.mp (List.nodup_cons.mp ab.nd).2).1
    refine ⟨ban,late_block ad nda eq (fun p h => List.mem_cons_of_mem _ (after p h)) away ?_ ban⟩
    intro z _ dz
    rw [eq]
    exact join_path (pathOfEdge before) (pathOfEdge dz)
  have us : u ⊆ s := fun _ h => by rw [esplit]; exact List.mem_append.mpr (.inl h)
  have vs : v ⊆ s := fun _ h => by
    rw [esplit]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  have uw : u.Sublist w := (List.Sublist.cons (a,b) (List.Sublist.refl u)).trans
    (List.sublist_append_right _ _)
  obtain ⟨bq,dq⟩ := forbid (I := Parents u a) (fun _ h => us h)
  obtain ⟨br,dr⟩ := forbid (I := Parents v a) (fun _ h => vs h)
  have cr : NoSend L es c R := no_return ac eqc nca (fun _ h => h)
  have mid {i : Nat} (h : path i a w) : path i a es ∧ path i c es := by
    rw [eqc]
    exact ⟨join_path h (pathRefl _ _),join_path h (pathOfEdge List.mem_cons_self)⟩
  have early {i : Nat} (h : path i a l) :
      path i a es ∧ path i b es ∧ path i c es := by
    rw [eq]
    exact ⟨join_path h (pathRefl _ _),join_path h (pathOfEdge List.mem_cons_self),
      join_path h (pathOfEdge (List.mem_cons_of_mem _ late))⟩
  have part {i : Nat} (e : (i,a) ∈ es) : (i,a) ∈ l ∨ (i,a) ∈ u ∨ (i,a) ∈ v := by
    simpa [eq,esplit,nab,nac] using e
  refine ⟨P,Q,R,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi e
    rcases part e with h | h | h
    · exact .inl ⟨area_parents hi h e,early (pathOfEdge h)⟩
    · exact .inr (.inl ⟨area_parents hi h e,mid (pathMono uw (pathOfEdge h))⟩)
    · exact .inr (.inr ⟨area_parents hi h e,pathOfEdge e⟩)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,pa,ip⟩ := area_ext_loose ab hi ext
    exact early (before_transfer ab.hf eq e pa ip)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,pa,ip⟩ := area_ext_loose ab hi ext
    exact mid (before_transfer ab.hf eqc e (uw.subset pa) ip)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,_,ip⟩ := area_ext_loose ab hi ext
    rw [e]
    exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
  · rintro i hi (h|h|h) <;> exact area_nosend_loose ab _ i hi h
  · rintro i hi (⟨_,h⟩|h)
    · exact bq i hi h
    · exact br i hi h
  · rintro i hi (⟨e,_⟩|h)
    · contradiction
    · exact cr i hi h
  · rintro i hi (h|h)
    · exact dq i hi h
    · exact dr i hi h
  · rintro i _ ⟨j,k,p,e,pl,_,back⟩
    rcases part (i:=p) (by rw [e]; simp) with h | h | h
    · exact .inl ⟨j,k,p,e,pl,h,back⟩
    · exact .inr (.inl ⟨j,k,p,e,pl,h,back⟩)
    · exact .inr (.inr ⟨j,k,p,e,pl,h,back⟩)

theorem first (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (ch : Chain es a b c d) (cl : Clear es [a,b,c,d]) :
    ∃ f P Q R, Trio es L a b c f P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  have nab : a ≠ b := ab.hi _ ch.ab
  have nac : a ≠ c := ab.hi _ ch.ac
  have nbc : b ≠ c := ab.hi _ ch.bc
  have ne : a ≠ d := fun h => (List.nodup_cons.mp ad.nd).1 (List.mem_cons.mpr (.inl h))
  have nba : ¬path b a es := fun p =>
    fresh_asymm ab.hf nab ch.ab (cl b (by simp) a (by simp) nab.symm p)
  have nca : ¬path c a es := fun p =>
    fresh_asymm ab.hf nac ch.ac (cl c (by simp) a (by simp) nac.symm p)
  have nda : ¬path d a es := fun p => ch.da (cl d (by simp) a (by simp) ne.symm p)
  have nad : ¬path a d es := fun p => ch.ad (cl a (by simp) d (by simp) ne p)
  obtain ⟨l,s,e⟩ := List.append_of_mem ch.ab
  by_cases late : (a,c) ∈ s
  · exact ⟨true,ordered ab ac ad e late ch.bd nba nca nda nad⟩
  · have early : (a,c) ∈ l := by simpa [e,nbc.symm,late] using ch.ac
    obtain ⟨u,v,h⟩ := List.append_of_mem early
    rw [h,List.append_assoc,List.cons_append] at e
    obtain ⟨P,Q,R,k,md,cover⟩ := ordered ac ab ad e (by simp) ch.cd nca nba nda nad
    refine ⟨false,P,Q,R,⟨?_,?_,k.eq,k.er,k.ma,?_,?_⟩,md,cover⟩
    · intro i hi pi
      rcases k.pa i hi pi with ⟨p,x,z,y⟩ | r
      · exact .inl ⟨p,x,y,z⟩
      · exact .inr r
    · intro i hi ext
      obtain ⟨x,z,y⟩ := k.ep i hi ext
      exact ⟨x,y,z⟩
    · simpa using k.mc
    · simpa using k.mb

end RA.Outer
