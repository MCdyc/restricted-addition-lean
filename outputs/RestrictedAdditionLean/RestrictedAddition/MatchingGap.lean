import RestrictedAddition.MatchingCount

namespace RA
namespace Matching

variable {M es fs : History} {U V C : List Nat} {d : Nat}

private theorem endpoints {a b : Nat} (h : (a,b) ∈ M) : a ∈ ends M ∧ b ∈ ends M := by
  induction M with
  | nil => contradiction
  | cons e M ih =>
    obtain ⟨x,y⟩ := e
    rcases List.mem_cons.mp h with eq | hm
    · simp only [Prod.mk.injEq] at eq
      simp [ends,eq.1,eq.2]
    · exact ⟨by simp [ends,(ih hm).1],by simp [ends,(ih hm).2]⟩

private theorem choice_nonempty (M : History) : ∃ C, C ∈ choices M := by
  induction M with
  | nil => exact ⟨[],by simp [choices]⟩
  | cons e M ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨C,hC⟩ := ih
    exact ⟨x::C,by simp [choices,hC]⟩

private theorem choice_data (hd : (ends M).Nodup) (h : C ∈ choices M) :
    C.Nodup ∧ C ⊆ ends M ∧ C.length = M.length ∧
      ∀ x ∈ C, ∀ y ∈ C, (x,y) ∉ M := by
  induction M generalizing C with
  | nil =>
    simp only [choices,List.mem_singleton] at h
    simp [h]
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    simp only [ends,List.nodup_cons,List.mem_cons,not_or] at hd
    obtain ⟨⟨ab,an⟩,bn,hn⟩ := hd
    simp only [choices,List.mem_append,List.mem_map] at h
    obtain ⟨z,D,hz,hm,rfl⟩ : ∃ z D, (z=a ∨ z=b) ∧ D ∈ choices M ∧ C=z::D := by
      rcases h with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩
      · exact ⟨a,D,.inl rfl,hD,rfl⟩
      · exact ⟨b,D,.inr rfl,hD,rfl⟩
    obtain ⟨nd,sub,hl,hp⟩ := ih hn hm
    have zn : z ∉ ends M := by grind
    have ad : a ∉ D := fun h => an (sub h)
    have bd : b ∉ D := fun h => bn (sub h)
    refine ⟨List.nodup_cons.mpr ⟨fun h => zn (sub h),nd⟩,?_,by simp [hl],?_⟩
    · intro x hx
      simp only [ends,List.mem_cons] at hx ⊢
      exact hx.elim (fun e => by grind) (fun h => .inr (.inr (sub h)))
    · intro x hx y hy edge
      simp only [List.mem_cons,Prod.mk.injEq] at hx hy edge
      rcases edge with eq | h
      · grind
      · have ⟨xm,ym⟩ := endpoints h
        have nx : x ≠ z := fun e => zn (e ▸ xm)
        have ny : y ≠ z := fun e => zn (e ▸ ym)
        exact hp _ (hx.resolve_left nx) _ (hy.resolve_left ny) h

private theorem choice_clique (hd : (ends M ++ U).Nodup)
    (hc : ExceptPairs (ends M ++ U) es M) (h : C ∈ choices M) :
    (C ++ U).Nodup ∧ (C ++ U) ⊆ (ends M ++ U) ∧ C.length = M.length ∧
    ∀ x ∈ C ++ U, ∀ y ∈ C ++ U, x ≠ y → adj es x y := by
  obtain ⟨dM,dU,disj⟩ := List.nodup_append.mp hd
  obtain ⟨nd,sub,hl,hp⟩ := choice_data dM h
  have inc : C ++ U ⊆ ends M ++ U :=
    List.append_subset.mpr ⟨sub.trans (List.subset_append_left _ _),List.subset_append_right _ _⟩
  have inC {x} (hx : x ∈ C ++ U) (hm : x ∈ ends M) : x ∈ C :=
    (List.mem_append.mp hx).resolve_right (fun hu => disj _ hm _ hu rfl)
  refine ⟨List.nodup_append.mpr ⟨nd,dU,fun x hx => disj x (sub hx)⟩,inc,hl,?_⟩
  intro x hx y hy ne
  apply hc _ (inc hx) _ (inc hy) ne
  · exact fun e => hp _ (inC hx (endpoints e).1) _ (inC hy (endpoints e).2) e
  · exact fun e => hp _ (inC hy (endpoints e).1) _ (inC hx (endpoints e).2) e

private theorem restrictHistory (hc : ExceptPairs V es M) :
    ∃ fs, fs.Sublist es ∧ inside V fs ∧ ExceptPairs V fs M := by
  let fs := es.filter (fun e => decide (e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2))
  have mem {x y} : (x,y) ∈ fs ↔ (x,y) ∈ es ∧ x ∈ V ∧ y ∈ V ∧ x ≠ y := by simp [fs]
  refine ⟨fs,List.filter_sublist,?_,?_⟩
  · intro ⟨u,v⟩ hm
    exact (mem.mp hm).2
  · intro x hx y hy ne h k
    exact (hc x hx y hy ne h k).imp (fun e => mem.mpr ⟨e,hx,hy,ne⟩)
      (fun e => mem.mpr ⟨e,hy,hx,ne.symm⟩)

private theorem has_edge (hd : (ends M ++ U).Nodup)
    (hc : ExceptPairs (ends M ++ U) es M) (h2 : 2 ≤ M.length) : es ≠ [] := by
  intro eq
  subst es
  obtain ⟨C,h⟩ := choice_nonempty M
  obtain ⟨nd,_,hl,adjacent⟩ := choice_clique hd hc h
  have ht : 2 ≤ (C ++ U).length := by rw [List.length_append]; omega
  generalize C ++ U = L at nd adjacent ht
  match L with
  | [] | [_] => simp at ht
  | x::y::L =>
    have ne : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have := adjacent x (by simp) y (by simp) ne
    simp [adj] at this

private def Rich (M es : History) (d y : Nat) : Prop :=
  ∃ X : List Nat, X.Nodup ∧ X ⊆ ends M ∧ (∀ x ∈ X, path x y es) ∧
    2*M.length < X.length + d

private theorem Rich.lift {y z : Nat} (h : Rich M es d y)
    (hp : ∀ x, path x y es → path x z fs) : Rich M fs d z := by
  obtain ⟨X,nd,sub,hx,large⟩ := h
  exact ⟨X,nd,sub,fun x h => hp x (hx x h),large⟩

/-- Either a row with all universal labels is rich, or the choices
of one endpoint per pair force at least 2^d such rows. -/
private theorem plenty {p : Nat} (hd : (ends M ++ U).Nodup)
    (hc : ExceptPairs (ends M ++ U) es M) (h2 : 2 ≤ M.length)
    (lift : ∀ y ∈ (ends M ++ U), ∃ z ∈ (ends M ++ U).erase p,
      ∀ x, path x y es → path x z es)
    (bad : ¬ ∃ y ∈ (ends M ++ U), (∀ x ∈ U, path x y es) ∧ Rich M es d y) :
    ∃ F : List Nat, F.Nodup ∧ F ⊆ (ends M ++ U).erase p ∧ 2^d ≤ F.length ∧
      ∀ z ∈ F, ∀ x ∈ U, path x z es := by
  classical
  let W := (ends M ++ U).erase p
  let F := W.filter (fun z => decide (∀ x ∈ U, path x z es))
  have mem (z) : z ∈ F ↔ z ∈ W ∧ ∀ x ∈ U, path x z es := by simp [F]
  have sub : F ⊆ W := fun {_} h => ((mem _).mp h).1
  refine ⟨F,List.Nodup.sublist List.filter_sublist (hd.erase p),sub,?_,
    fun z hz => ((mem z).mp hz).2⟩
  apply matching_count (R:=fun x y => path x y es) (List.nodup_append.mp hd).1
  · intro C hm
    obtain ⟨nd,inc,hl,hc'⟩ := choice_clique hd hc hm
    have ne : C ++ U ≠ [] := List.ne_nil_iff_length_pos.mpr (by rw [List.length_append]; omega)
    obtain ⟨y,hy,reach⟩ := clique_path nd ne hc'
    obtain ⟨z,hz,hz'⟩ := lift y (inc hy)
    exact ⟨z,(mem z).mpr ⟨hz,fun x hx => hz' _ (reach _ (List.mem_append.mpr (.inr hx)))⟩,
      fun x hx => hz' _ (reach _ (List.mem_append.mpr (.inl hx)))⟩
  · intro y hy X nd inc hx
    exact Nat.le_of_not_gt (fun too => bad ⟨y,List.mem_of_mem_erase (sub hy),
      ((mem y).mp hy).2,X,nd,inc,hx,too⟩)

private theorem many_aux (N : Nat) (hn : U.length ≤ N) (hd : (ends M ++ U).Nodup)
    (hc : ExceptPairs (ends M ++ U) es M) (h2 : 2 ≤ M.length) (exp : 2*M.length ≤ 2^d) :
    ∃ y ∈ (ends M ++ U), (∀ x ∈ U, path x y es) ∧ Rich M es d y := by
  induction N using Nat.strongRecOn generalizing U es with
  | ind N ih =>
    obtain ⟨fs,sub,hi,hcf⟩ := restrictHistory hc
    suffices ∃ y ∈ (ends M ++ U), (∀ x ∈ U, path x y fs) ∧ Rich M fs d y by
      obtain ⟨y,hy,hp,ht⟩ := this
      exact ⟨y,hy,fun x hx => pathMono sub (hp x hx),ht.lift (fun _ => pathMono sub)⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨p,hp,lift⟩ := omit_one hi (has_edge hd hcf h2)
    obtain ⟨F,fd,fsub,flen,fall⟩ := plenty hd hcf h2 lift bad
    obtain ⟨dM,dU,disj⟩ := List.nodup_append.mp hd
    have witness : ∀ u ∈ U, ∃ z ∈ (ends M ++ U).erase p, ¬ path u z fs ∧
        ∀ x ∈ U, x ≠ u → path x z fs := by
      intro u hmem
      have incl : ends M ++ U.erase u ⊆ ends M ++ U :=
        List.append_subset.mpr ⟨List.subset_append_left _ _,
          List.erase_subset.trans (List.subset_append_right _ _)⟩
      have nd : (ends M ++ U.erase u).Nodup :=
        List.nodup_append.mpr ⟨dM,dU.erase u,fun x hx y hy =>
          disj x hx y (List.mem_of_mem_erase hy)⟩
      have edge : ExceptPairs (ends M ++ U.erase u) fs M :=
        fun x hx y hy => hcf x (incl hx) y (incl hy)
      have smaller : (U.erase u).length < N := by
        have := List.length_pos_of_mem hmem
        rw [List.length_erase_of_mem hmem]
        omega
      obtain ⟨y,hy,all,ht⟩ := ih _ smaller (Nat.le_refl _) nd edge
      obtain ⟨z,hz,hz'⟩ := lift _ (incl hy)
      have rest (x : Nat) (hx : x ∈ U) (e : x ≠ u) : path x z fs :=
        hz' _ (all _ ((List.mem_erase_of_ne e).mpr hx))
      refine ⟨z,hz,?_,rest⟩
      intro pu
      apply bad
      refine ⟨z,List.mem_of_mem_erase hz,?_,ht.lift hz'⟩
      intro x hx
      by_cases e : x = u
      · exact e.symm ▸ pu
      · exact rest x hx e
    obtain ⟨L,ld,lsub,llen,lmiss⟩ := holes dU witness
    have nodup : (F ++ L).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨fd,ld,?_⟩
      intro x hx y hy e
      subst y
      exact lmiss x hy (fall x hx)
    have impossible := nodup.length_le_of_subset (List.append_subset.mpr ⟨fsub,lsub⟩)
    rw [List.length_append,llen,List.length_erase_of_mem hp,List.length_append,ends_length] at impossible
    omega

end Matching

/-- A matching of r absent pairs together with universal vertices U
forces one row covering U and more than 2r-d endpoints if 2^d ≥ 2r. -/
theorem matching_many {M es : History} {U : List Nat} {d : Nat}
    (hd : (ends M ++ U).Nodup) (hc : ExceptPairs (ends M ++ U) es M)
    (h2 : 2 ≤ M.length) (hexp : 2*M.length ≤ 2^d) :
    ∃ y ∈ (ends M ++ U), (∀ x ∈ U, path x y es) ∧
      ∃ X : List Nat, X.Nodup ∧ X ⊆ ends M ∧ (∀ x ∈ X, path x y es) ∧
        2*M.length < X.length + d :=
  Matching.many_aux U.length (Nat.le_refl _) hd hc h2 hexp

theorem matching_gap {M es : History} {U V : List Nat} {m : Nat}
    (hd : V.Nodup) (hp : V.Perm (ends M ++ U)) (hc : ExceptPairs V es M)
    (hr : RowBoundOn V m es) (h2 : 2 ≤ M.length)
    (hexp : 2*M.length ≤ 2^(V.length-m)) : False := by
  have nd := hp.nodup_iff.mp hd
  have edges : ExceptPairs (ends M ++ U) es M :=
    fun x hx y hy => hc x (hp.symm.subset hx) y (hp.symm.subset hy)
  obtain ⟨y,hy,all,X,xd,sub,xp,xlen⟩ := matching_many nd edges h2 hexp
  obtain ⟨S,cover,hl⟩ := hr _ (hp.symm.subset hy)
  obtain ⟨_,ud,disj⟩ := List.nodup_append.mp nd
  have xs : X ⊆ S := fun {_} h => cover _ (xp _ h)
  have us : U ⊆ S := fun {_} h => cover _ (all _ h)
  have ds : (X ++ U).Nodup :=
    List.nodup_append.mpr ⟨xd,ud,fun x hx => disj x (sub hx)⟩
  have len := ds.length_le_of_subset (List.append_subset.mpr ⟨xs,us⟩)
  have lenV := hp.length_eq
  rw [List.length_append,ends_length] at lenV
  rw [List.length_append] at len
  have maxX := xd.length_le_of_subset sub
  rw [ends_length] at maxX
  omega

end RA
