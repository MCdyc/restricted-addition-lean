import RestrictedAddition.HiddenWindow

namespace RA

variable {V : List Nat} {es fs : History} {h x v : Nat}

/-- Every initial segment is minimal under path-decreasing permutations. -/
def PrefixRigid (V : List Nat) (es : History) : Prop :=
  ∀ a : History, a <+: es → ∀ b : History, b.Perm a →
    (∀ i j, path i j b → path i j a) →
    ∀ i ∈ V, ∀ j ∈ V, path i j a → path i j b

private def supportPairs (V : List Nat) (es : History) : History :=
  (V.flatMap fun i => V.map fun j => (i,j)).filter (fun e => reaches e.1 e.2 es)

private theorem pair_subset (V : List Nat)
    (sub : ∀ i j, path i j fs → path i j es) :
    (supportPairs V fs).Sublist (supportPairs V es) := by
  suffices ∀ W : History, (W.filter (fun e => reaches e.1 e.2 fs)).Sublist
      (W.filter (fun e => reaches e.1 e.2 es)) by exact this _
  intro W
  induction W with
  | nil => exact .refl _
  | cons e W ih =>
    simp only [List.filter_cons,reaches_spec]
    split <;> split
    · exact ih.cons_cons _
    · rename_i yes no
      exact (no ((reaches_spec _ _ _).mpr (sub _ _ ((reaches_spec _ _ _).mp yes)))).elim
    · exact ih.cons _
    · exact ih

private theorem support_same (V : List Nat)
    (eq : supportPairs V fs = supportPairs V es) :
    ∀ i ∈ V, ∀ j ∈ V, path i j es → path i j fs := by
  intro i vi j vj go
  have h : (i,j) ∈ supportPairs V es := by
    simp [supportPairs,vi,vj,reaches_spec,go]
  rw [← eq] at h
  exact (reaches_spec _ _ _).mp (List.mem_filter.mp h).2

private theorem last_rigid (V : List Nat) (es : History) :
    ∃ f : History, f.Perm es ∧ (∀ i j, path i j f → path i j es) ∧
      ∀ b : History, b.Perm f → (∀ i j, path i j b → path i j f) →
        ∀ i ∈ V, ∀ j ∈ V, path i j f → path i j b := by
  obtain ⟨_,⟨f,perm,sub,rfl⟩,least⟩ := least_of_example
    (fun k => ∃ f : History, f.Perm es ∧ (∀ i j, path i j f → path i j es) ∧
      (supportPairs V f).length = k) ⟨_,es,.refl _,fun _ _ h => h,rfl⟩
  refine ⟨f,perm,sub,?_⟩
  intro b r keep
  apply support_same
  apply (pair_subset V keep).eq_of_length_le
  exact Nat.le_of_not_lt (fun lt => least _ lt
    ⟨b,r.trans perm,fun i j t => sub i j (keep i j t),rfl⟩)

/-- Normalize all prefixes in one history. First fix a minimal support
for the whole history, then normalize the list before its last transfer.
Shrinking an earlier prefix cannot increase the final support. -/
theorem normalize_prefixes (V : List Nat) (es : History) :
    ∃ f : History, f.Perm es ∧ (∀ i j, path i j f → path i j es) ∧ PrefixRigid V f := by
  suffices ∀ n, ∀ a : History, a.length ≤ n →
      ∃ f : History, f.Perm a ∧ (∀ i j, path i j f → path i j a) ∧ PrefixRigid V f
      by exact this es.length _ (Nat.le_refl _)
  have empty : PrefixRigid V [] := by
    intro a pa b pm _ i _ j _ t
    have az : a = [] := List.eq_nil_of_length_eq_zero (by simpa using pa.length_le)
    have bz : b = [] := List.eq_nil_of_length_eq_zero (by simpa [az] using pm.length_eq)
    simpa only [az,bz] using t
  intro n
  induction n with
  | zero =>
    intro a bound
    have az := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst a
    exact ⟨_,.refl _,fun _ _ t => t,empty⟩
  | succ n ih =>
    intro a bound
    obtain ⟨f,perm,keep,rigid⟩ := last_rigid V a
    cases eq : f.reverse with
    | nil =>
      have fe : f = [] := by simpa using congrArg List.reverse eq
      subst f
      exact ⟨[],perm,keep,empty⟩
    | cons e r =>
      have fe : f = r.reverse ++ [e] := by
        simpa using congrArg List.reverse eq
      subst f
      have less : r.reverse.length ≤ n := by
        have size := perm.length_eq
        simp only [List.length_append,List.length_singleton] at size
        omega
      obtain ⟨g,p,w,ok⟩ := ih _ less
      have q := p.append_right [e]
      have changed (i j : Nat) (t : path i j (g ++ [e])) :
          path i j (r.reverse ++ [e]) := by
        obtain ⟨u,v⟩ := e
        exact Quad.path_last.mpr ((Quad.path_last.mp t).imp (w _ _)
          (fun z => ⟨z.1,w _ _ z.2⟩))
      refine ⟨_,q.trans perm,fun i j t => keep i j (changed i j t),?_⟩
      intro s ps
      have pg : g <+: g ++ [e] := ⟨_,rfl⟩
      rcases List.prefix_or_prefix_of_prefix ps pg with small | big
      · exact ok s small
      by_cases same : s.length = g.length
      · exact ok s (by rw [← big.eq_of_length same.symm]; exact List.prefix_refl _)
      have sz := ps.length_le
      have gz := big.length_le
      have eq : s = g ++ [e] := ps.eq_of_length (by
        simp only [List.length_append,List.length_singleton] at sz ⊢
        omega)
      subst s
      intro b rb sb i vi j vj t
      exact rigid b (rb.trans q) (fun i j h => changed i j (sb i j h))
        i vi j vj (changed i j t)

private theorem first_delivery (ne : x ≠ v) (hit : path x v es) :
    ∃ a r : History, ∃ b : Nat, es = a ++ (b,v) :: r ∧
      ¬path x v a ∧ path x v (a ++ [(b,v)]) := by
  suffices ∀ s : History, path x v s.reverse →
      ∃ a r : History, ∃ b : Nat, s.reverse = a ++ (b,v) :: r ∧
        ¬path x v a ∧ path x v (a ++ [(b,v)]) by
    simpa only [List.reverse_reverse] using this es.reverse (by simpa)
  intro s
  induction s with
  | nil => exact fun h => (ne h).elim
  | cons e s ih =>
    rw [List.reverse_cons]
    intro h
    by_cases yes : path x v s.reverse
    · obtain ⟨a,r,b,he,no,go⟩ := ih yes
      exact ⟨a,r++[e],b,by simp [he],no,go⟩
    · obtain ⟨b,c⟩ := e
      have eq := ((Quad.path_last.mp h).resolve_left yes).1
      subst c
      exact ⟨_,[],b,rfl,yes,h⟩

theorem PrefixRigid.locked (p : PrefixRigid V es) (hi : inside V es) (hf : fresh es)
    (hx : x ∈ V) (hv : v ∈ V) (ne : x ≠ v) (na : (x,v) ∉ es)
    (hit : path x v es) : LockedRoute x v es := by
  obtain ⟨a,r,b,eq,no,first⟩ := first_delivery ne hit
  have pre : a ++ [(b,v)] <+: es := ⟨r,by simp [eq]⟩
  have lock : pinned x v (a ++ [(b,v)]) := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨g,perm,_,_,keep,abs⟩ := unpin_hidden
      (fun _ h => hi _ (pre.subset h)) (List.Pairwise.sublist pre.sublist hf)
      ne (fun h => na (pre.subset h)) fail
    exact abs (p _ pre _ perm keep x hx v hv first)
  obtain ⟨l,m,u,left,t,k⟩ := window_pin no lock
  exact ⟨l,m,r,u,b,by simp [eq,left],t,k,left ▸ no⟩

/-- A single normalization preserves the threshold, the extremal
properties and all reachable pairs of a thin peak. -/
theorem ThinPeak.sync_rigid (p : ThinPeak V es h) :
    ∃ fs : History, fs.Perm es ∧ ThinPeak V fs h ∧
      (∀ i ∈ V, ∀ j ∈ V, path i j fs ↔ path i j es) ∧ PrefixRigid V fs := by
  obtain ⟨f,perm,sub,normal⟩ := normalize_prefixes V es
  have fi : inside V f := fun e he => p.hi e (perm.mem_iff.mp he)
  have ff : fresh f := by
    apply perm.symm.pairwise p.hf
    intro a b t
    exact ⟨Ne.symm t.1,fun z => t.2 (congrArg Prod.swap z.symm)⟩
  have len := perm.length_eq
  have back := p.rigid _ fi ff len sub
  have eq : ∀ i ∈ V, ∀ j ∈ V, path i j f ↔ path i j es :=
    fun i vi j vj => ⟨sub i j,back i vi j vj⟩
  have same (k : Nat) : rowOverflow V f k = rowOverflow V es k := by
    unfold rowOverflow
    apply congrArg List.sum
    apply List.map_congr_left
    intro j vj
    have e : width V f j = width V es j := by
      unfold width
      apply congrArg List.length
      apply List.filter_congr
      intro i vi
      apply Bool.eq_iff_iff.mpr
      simpa only [reaches_spec] using eq i vi j vj
    exact congrArg (fun t => t-k) e
  refine ⟨f,perm,⟨⟨p.nd,fi,ff,p.pos,?_,p.minimal,?_,?_,?_⟩,?_⟩,eq,normal⟩
  · rw [same,len]
    exact p.bad
  · intro a b i fr pos
    rw [same,len]
    exact p.best a b i fr pos
  · intro a b i fr pos lt
    rw [same,len]
    exact p.strict a b i fr pos (len ▸ lt)
  · intro k pos lt
    rw [same,same]
    exact p.first k pos lt
  · intro g gi gf gl gs i vi j vj t
    exact p.rigid g gi gf (gl.trans len) (fun a b u => sub a b (gs a b u))
      i vi j vj (sub i j t)

/-- All hidden pairs simultaneously have a locked route in one
permutation of the history. -/
theorem ThinPeak.sync (p : ThinPeak V es h) :
    ∃ fs : History, fs.Perm es ∧ ThinPeak V fs h ∧
      (∀ i ∈ V, ∀ j ∈ V, path i j fs ↔ path i j es) ∧
      ∀ x ∈ V, ∀ v ∈ V, x ≠ v → (x,v) ∉ fs → path x v fs → LockedRoute x v fs := by
  obtain ⟨f,perm,thin,eq,norm⟩ := p.sync_rigid
  exact ⟨f,perm,thin,eq,fun _ a _ b => norm.locked thin.hi thin.hf a b⟩

/-- Every prefix of a normalized history enjoys the same minimality. -/
theorem PrefixRigid.prefix (p : PrefixRigid V es) (sub : fs <+: es) :
    PrefixRigid V fs := fun _ h => p _ (h.trans sub)

/-- In any prefix, an indirect-only label has a return in decreasing time. -/
theorem PrefixRigid.return_path (p : PrefixRigid V es) (hi : inside V es)
    (hf : fresh es) (sub : fs <+: es) (hx : x ∈ V) (hv : v ∈ V)
    (na : (x,v) ∉ fs) (hit : path x v fs) : path v x fs.reverse := by
  by_cases eq : x = v
  · subst v; exact pathRefl _ _
  have si : inside V fs := fun _ he => hi _ (sub.subset he)
  obtain ⟨l,m,r,a,b,split,_,rev,_⟩ :=
    (p.prefix sub).locked si (List.Pairwise.sublist sub.sublist hf) hx hv eq na hit
  rw [split,List.reverse_append,List.reverse_cons,List.reverse_append]
  exact pathMono (((List.sublist_append_right _ _).trans
    (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)) rev

private theorem static_path (s : fs ⊆ es) (hit : path x v fs) : Back es v x := by
  induction fs generalizing x with
  | nil =>
    change x = v at hit
    subst x
    exact .here
  | cons e fs ih =>
    obtain ⟨head,tail⟩ := List.cons_subset.mp s
    rcases hit with t | ⟨rfl,t⟩
    · exact ih tail t
    · exact .prev head (ih tail t)

/-- At every stage, each path across two different strongly connected
components already has a direct transfer in that prefix. -/
theorem PrefixRigid.cross (p : PrefixRigid V es) (hi : inside V es) (hf : fresh es)
    (sub : fs <+: es) (hx : x ∈ V) (hv : v ∈ V)
    (sep : ¬SameComponent fs x v) (hit : path x v fs) : (x,v) ∈ fs := by
  apply Classical.byContradiction
  intro na
  exact sep ⟨static_path (List.Subset.refl _) hit,
    static_path (List.reverse_perm fs).subset (p.return_path hi hf sub hx hv na hit)⟩

end RA
