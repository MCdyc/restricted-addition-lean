import RestrictedAddition.Temporal

/-!
We use induction on the number of vertices. The first transfer u → v
splits a hypothetical counterexample into two smaller induced histories.
-/
namespace RA

theorem pathRefl (x : Nat) (es : History) : path x x es := by
  induction es with
  | nil => exact rfl
  | cons e es ih => exact Or.inl ih

theorem pathOfEdge {x y : Nat} {es : History} (h : (x,y) ∈ es) : path x y es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rcases List.mem_cons.mp h with h | h
    · subst e
      exact Or.inr ⟨rfl, pathRefl _ _⟩
    · exact Or.inl (ih h)

theorem pathMono {a b : History} (h : a.Sublist b) {x y : Nat} :
    path x y a → path x y b := by
  induction h generalizing x with
  | slnil => exact id
  | cons _ _ ih => exact fun h => Or.inl (ih h)
  | cons_cons e h ih =>
    simp only [path]
    exact fun p => p.imp ih (fun q => ⟨q.1, ih q.2⟩)

theorem viaMono {a b : History} (h : a.Sublist b) {x y : Nat} :
    via x y a → via x y b := by
  induction h with
  | slnil => exact id
  | cons _ _ ih => exact fun h => Or.inl (ih h)
  | cons_cons e h ih =>
    simp only [via]
    exact fun p => p.imp ih (fun q => ⟨q.1, pathMono h q.2⟩)

private theorem viaFacts {es : History} {V : List Nat} {x y : Nat}
    (hi : inside V es) (h : via x y es) : x ∈ V ∧ path x y es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rw [via] at h
    rw [path]
    rcases h with h | ⟨rfl, h⟩
    · obtain ⟨a, b⟩ := ih (fun f hf => hi f (List.mem_cons_of_mem e hf)) h
      exact ⟨a, Or.inl b⟩
    · exact ⟨(hi e (by simp)).2.1, Or.inl h⟩

private def induce (es : History) (S : List Nat) : History :=
  es.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))

private theorem inducedEdge {es : History} {S : List Nat} {e : Edge} :
    e ∈ induce es S ↔ e ∈ es ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  simp [induce]

private theorem inducedInside {es : History} {V : List Nat} (hi : inside V es)
    (S : List Nat) : inside S (induce es S) := by
  intro e he
  obtain ⟨m,x,y⟩ := inducedEdge.mp he
  exact ⟨x,y,(hi e m).2.2⟩

private theorem inducedAdj {es : History} {S : List Nat} {x y : Nat}
    (h : adj es x y) (hx : x ∈ S) (hy : y ∈ S) : adj (induce es S) x y := by
  exact h.imp (fun a => inducedEdge.mpr ⟨a,hx,hy⟩)
    (fun a => inducedEdge.mpr ⟨a,hy,hx⟩)

private theorem inducedBlock {es : History} {S V : List Nat} {x y : Nat}
    (hi : inside V es) (h : block es x y) (hx : x ∈ S) (hy : y ∈ S) :
    block (induce es S) x y := by
  have sub : (induce es S).Sublist es := List.filter_sublist
  refine ⟨inducedEdge.mpr ⟨h.1,hx,hy⟩, fun p => h.2.1 (pathMono sub p), ?_⟩
  intro z hp
  exact inducedAdj (h.2.2 z (viaMono sub hp))
    (viaFacts (inducedInside hi S) hp).1 hy

/-- Follow blocking edges from v, stopping a branch as soon as v cannot
reach its endpoint in time order. -/
private inductive Branch (es : History) (v : Nat) : Nat → Prop
  | start : Branch es v v
  | grow {x y} : Branch es v x → path v x es → block es x y → Branch es v y

private theorem lastBranch {es : History} {v y : Nat} (h : Branch es v y)
    (hne : y ≠ v) : ∃ x, Branch es v x ∧ path v x es ∧ block es x y := by
  cases h with
  | start => contradiction
  | grow hb hp hk => exact ⟨_,hb,hp,hk⟩

private theorem pivotAux (N : Nat) (V : List Nat) (es : History)
    (size : V.length ≤ N) (nonempty : V ≠ []) (hi : inside V es) :
    ∃ v ∈ V, ∀ x, ¬ block es x v := by
  classical
  induction N generalizing V es with
  | zero =>
    have := List.ne_nil_iff_length_pos.mp nonempty
    omega
  | succ N ih =>
    apply Classical.byContradiction
    intro bad
    have incoming : ∀ v ∈ V, ∃ x, block es x v := by
      intro v hv
      apply Classical.byContradiction
      intro none
      exact bad ⟨v,hv,fun x h => none ⟨x,h⟩⟩
    have smaller (P : Nat → Prop) (yes no : Nat) (hy : yes ∈ V) (hn : no ∈ V)
        (py : P yes) (pn : ¬ P no) :
        ∃ w ∈ V.filter (fun x => decide (P x)),
          ∀ x, ¬ block (induce es (V.filter (fun a => decide (P a)))) x w := by
      have ym : yes ∈ V.filter (fun x => decide (P x)) := by simp [hy,py]
      have lt : (V.filter (fun x => decide (P x))).length < V.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨no, hn, by simp [pn]⟩
      exact ih _ _ (by omega) (List.ne_nil_of_mem ym) (inducedInside hi _)
    cases es with
    | nil =>
      obtain ⟨x,hx⟩ := incoming _ (List.head_mem nonempty)
      exact List.not_mem_nil hx.1
    | cons e rest =>
      obtain ⟨u,v⟩ := e
      let L : History := (u,v) :: rest
      have h0 : u ∈ V ∧ v ∈ V ∧ u ≠ v := hi (u,v) (by simp)
      obtain ⟨hu,hv,huv⟩ := h0
      have reach (x) (p : path v x L) : path v x rest := by
        simpa [L,path, Ne.symm huv] using p
      have bv : Branch L v v := .start
      have bu : ¬ Branch L v u := by
        intro h
        obtain ⟨x,_,p,b⟩ := lastBranch h huv
        exact b.2.1 (Or.inr ⟨rfl, reach x p⟩)
      have touch {y} (h : Branch L v y) (ne : y ≠ v) : adj L v y := by
        obtain ⟨x,_,p,b⟩ := lastBranch h ne
        exact b.2.2 v (Or.inr ⟨rfl, reach x p⟩)
      -- The complement contains u. Its pivot has a blocker from the branch.
      obtain ⟨w,mw,nw⟩ := smaller (fun z => ¬ Branch L v z) u v hu hv bu
        (fun f => f bv)
      simp only [List.mem_filter, decide_eq_true_eq] at mw
      obtain ⟨x,bx⟩ := incoming w mw.1
      have xx : x ∈ V := (hi (x,w) bx.1).1
      have brx : Branch L v x := by
        apply Classical.byContradiction
        intro h
        exact nw x (inducedBlock hi bx (by simp [h,xx]) (by simp [mw.1,mw.2]))
      have miss : ¬ path v x L := fun p => mw.2 (.grow brx p bx)
      -- x closes the branch back to v. Every other vertex there touched v.
      obtain ⟨y,my,ny⟩ := smaller (Branch L v) v u hv hu bv bu
      simp only [List.mem_filter, decide_eq_true_eq] at my
      by_cases yv : y = v
      · subst y
        have xv : x ≠ v := by intro hx; subst x; exact miss (pathRefl _ _)
        have back : (x,v) ∈ L := (touch brx xv).resolve_left
          (fun h => miss (pathOfEdge h))
        let S := V.filter (fun a => decide (Branch L v a))
        have mx : x ∈ S := by simp [S,xx,brx]
        have mv : v ∈ S := by simp [S,hv,bv]
        have sub : (induce L S).Sublist L := List.filter_sublist
        apply ny x
        refine ⟨inducedEdge.mpr ⟨back,mx,mv⟩,fun p => miss (pathMono sub p),?_⟩
        intro z hp
        obtain ⟨mz,pz⟩ := viaFacts (inducedInside hi S) hp
        have zv : z ≠ v := by intro h; subst z; exact miss (pathMono sub pz)
        have bz : Branch L v z := of_decide_eq_true (List.mem_filter.mp mz).2
        exact inducedAdj (Or.symm (touch bz zv)) mz mv
      · obtain ⟨z,bz,_,bk⟩ := lastBranch my.2 yv
        have zz : z ∈ V := (hi (z,y) bk.1).1
        exact ny z (inducedBlock hi bk (by simp [zz,bz]) (by simp [my.1,my.2]))

theorem exists_pivot {V : List Nat} {es : History}
    (hne : V ≠ []) (hi : inside V es) : ∃ v ∈ V, ∀ x, ¬ block es x v :=
  pivotAux V.length V es (Nat.le_refl _) hne hi

end RA
