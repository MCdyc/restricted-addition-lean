import RestrictedAddition.PairArea

namespace RA.Pair

private theorem switch_side {es : History} {L : List Nat} {a b : Nat}
    (base : Base es L a b) : Base es L b a := by
  have perm : (a::b::L).Perm (b::a::L) := List.Perm.swap _ _ _
  refine ⟨?_,base.hf,perm.nodup_iff.mp base.nd,base.ho,base.hc⟩
  intro e he
  obtain ⟨ha,hb,ne⟩ := base.hi _ he
  exact ⟨perm.subset ha,perm.subset hb,ne⟩

theorem join_path {l s : History} {x y z : Nat}
    (h : path x y l) (k : path y z s) : path x z (l ++ s) := by
  induction l generalizing x with
  | nil => exact h.symm ▸ k
  | cons e l ih =>
    rw [path] at h
    exact h.imp ih fun t => ⟨t.1,ih t.2⟩

theorem earlier_prefix {l s u v : History} {e : Edge}
    (hf : fresh (l ++ s)) (eq : l ++ s = u ++ e::v) (he : e ∈ l) :
    (u ++ [e]).Sublist l := by
  induction l generalizing u with
  | nil => contradiction
  | cons f l ih =>
    obtain ⟨no,hf⟩ := List.pairwise_cons.mp hf
    cases u with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
      exact eq.1 ▸ List.Sublist.cons_cons e (List.nil_sublist l)
    | cons g u =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      have inside : e ∈ l ++ s := by rw [eq]; simp
      have ne : e ≠ f := (no e inside).1.symm
      exact List.Sublist.cons_cons _ (ih hf eq ((List.mem_cons.mp he).resolve_left ne))

theorem later_suffix {l s u v : History} {e : Edge}
    (hf : fresh (l ++ s)) (eq : l ++ s = u ++ e::v) (he : e ∈ s) :
    v ⊆ s := by
  induction l generalizing u with
  | nil =>
    simp only [List.nil_append] at eq
    rw [eq]
    exact fun _ h => List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  | cons f l ih =>
    obtain ⟨no,hf⟩ := List.pairwise_cons.mp hf
    cases u with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
      exact ((no e (List.mem_append.mpr (.inr he))).1 eq.1).elim
    | cons g u =>
      simp only [List.cons_append,List.cons.injEq] at eq
      exact ih hf eq.2

private theorem to_target {es u v : History} {i p a : Nat}
    (eq : es = u ++ (p,a)::v) (hi : (i,p) ∈ u) : path i a es := by
  rw [eq]
  exact join_path (pathOfEdge hi) (pathOfEdge List.mem_cons_self)

/-- Split the direct senders at a transfer from a to b or its area.
The earlier side also reaches b or its area, while the later side
cannot receive a transfer from b. -/
theorem split_cut {es l s : History} {L : List Nat} {a b x : Nat}
    (base : Base es L a b) (rev : (b,a) ∉ es) (hn : ¬ path b a es)
    (he : es = l ++ (a,x)::s)
    (hx : x = b ∨ x ∈ L ∧ Area es L b (fun _ => True) x)
    (last : NoSend L s b (Area es L a (fun _ => True))) :
    ∃ P Q U E D : Pred, Cut es L a b P Q U E D ∧ NoSend L es b Q ∧
      (∀ i, P i ∨ Q i → Area es L a (fun _ => True) i) ∧
      (∀ i, U i → Area es L b (fun _ => True) i) := by
  let E := Parents l a
  let D := Parents s a
  let P := Area es L a E
  let Q := Area es L a D
  let U := Area es L b (fun _ => True)
  have opp := switch_side base
  have fl : fresh (l ++ (a,x)::s) := he ▸ base.hf
  have ax : a ≠ x := (base.hi (a,x) (by rw [he]; simp)).2.2
  have block : NoSend L es b Q := by
    intro i hi hq send
    obtain ⟨u,v,p,ep,_,hp,z,hz,harea,hbz⟩ := area_cross base hn hi hq send
    have late : (p,a) ∈ (a,x)::s := List.mem_cons_of_mem _ hp
    have sub := later_suffix fl (he.symm.trans ep) late
    have bz : (b,z) ∈ s := (List.mem_cons.mp (sub hbz)).resolve_left (by
      have ne : a ≠ b := by
        have nd := base.nd
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        exact nd.1.1
      simp [ne.symm])
    exact last z hz (area_mono (fun _ _ => trivial) harea) bz
  have outside {i : Nat} (hi : i ∈ L) (h : Ext L es U i) : Knows es b i := by
    obtain ⟨u,v,p,eq,_,_,hip⟩ := area_ext opp hi h
    exact to_target eq hip
  have carry {i : Nat} (hi : i ∈ L) (h : path i a l) : U i ∨ Knows es b i := by
    have px : path i x es := by
      rw [he]
      exact join_path h (pathOfEdge List.mem_cons_self)
    rcases hx with eq | ⟨xl,xu⟩
    · exact .inr (eq ▸ px)
    · by_cases ui : U i
      · exact .inl ui
      · have ne : i ≠ x := fun e => ui (e.symm ▸ xu)
        exact .inr (outside hi ⟨ui,x,xl,xu,base.hc i x xl ne px⟩)
  refine ⟨P,Q,U,E,D,⟨rev,?_,?_,?_,?_,area_nosend base E,area_nosend base D,
    area_nosend opp _,.inl block,?_,?_,fun _ => outside⟩,block,?_,fun _ => id⟩
  · intro i _
    constructor
    · simp [Parents,E,D,he,ax]
    · intro ⟨early,late⟩
      have both := (List.pairwise_append.mp fl).2.2 (i,a) early (i,a)
        (List.mem_cons_of_mem _ late)
      exact both.1 rfl
  · intro i hi hearly
    have mem : (i,a) ∈ es := by rw [he]; exact List.mem_append.mpr (.inl hearly)
    exact ⟨area_parents hi hearly mem,carry hi (pathOfEdge hearly)⟩
  · intro i hi late
    exact area_parents hi late (by rw [he]; exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ late)))
  · exact fun i hi hp => area_parents hi trivial hp
  · intro i hi ext
    obtain ⟨u,v,p,eq,_,early,hip⟩ := area_ext base hi ext
    have sub := earlier_prefix fl (he.symm.trans eq) early
    have pa : path i a (u ++ [(p,a)]) := join_path (pathOfEdge hip) (pathOfEdge (by simp))
    exact ⟨to_target eq hip,carry hi (pathMono sub pa)⟩
  · intro i hi ext
    obtain ⟨u,v,p,eq,_,_,hip⟩ := area_ext base hi ext
    exact to_target eq hip
  · intro i h
    rcases h with hp | hq
    · exact area_mono (fun _ _ => trivial) hp
    · exact area_mono (fun _ _ => trivial) hq

end RA.Pair
