import RestrictedAddition.AllocationBound

namespace RA

private theorem prefix_deg_sum {D : List Nat} {q : History} (nd : D.Nodup)
    (hi : inside D q) : (D.map (Grouped.deg q)).sum = q.length := by
  induction q with
  | nil =>
    have zero : Grouped.deg [] = fun _ => 0 := rfl
    simp [zero,List.map_const',List.sum_replicate_nat]
  | cons e q ih =>
    obtain ⟨x,y⟩ := e
    have hy : y ∈ D := (hi _ List.mem_cons_self).2.1
    have rest := ih (fun e he => hi _ (List.mem_cons_of_mem _ he))
    have p := List.perm_cons_erase hy
    have same : (D.erase y).map (Grouped.deg ((x,y)::q)) =
        (D.erase y).map (Grouped.deg q) := by
      apply List.map_congr_left
      intro i h
      have ne := (nd.mem_erase_iff.mp h).1
      simp [Grouped.deg,senders,ne.symm]
    rw [(p.map _).sum_nat,List.map_cons,List.sum_cons,same]
    rw [(p.map _).sum_nat,List.map_cons,List.sum_cons] at rest
    have step : Grouped.deg ((x,y)::q) y = Grouped.deg q y + 1 := by simp [Grouped.deg,senders]
    rw [step,List.length_cons]
    omega

private theorem prefix_skip {u x v : Nat} {q : History} {D : List Nat} (ne : u ≠ x)
    (h : path u v (D.map (fun y => (x,y)) ++ q)) : path u v q := by
  induction D with
  | nil => exact h
  | cons y D ih =>
    rcases h with h | ⟨e,_⟩
    · exact ih h
    · exact (ne e).elim

private theorem prefix_target {u v : Nat} {q : History} {D : List Nat}
    (hi : inside D q) (ne : u ≠ v) (h : path u v q) : v ∈ D := by
  induction q generalizing u with
  | nil => exact (ne h).elim
  | cons e q ih =>
    have ht : inside D q := fun f hf => hi _ (List.mem_cons_of_mem _ hf)
    rcases h with h | ⟨_,h⟩
    · exact ih ht ne h
    · by_cases eq : e.2 = v
      · exact eq ▸ (hi e List.mem_cons_self).2.1
      · exact ih ht eq h

private theorem prefix_edges {D : List Nat} (nd : D.Nodup) :
    ∃ q : History, inside D q ∧ fresh q ∧ CleanRows q D ∧
      q.length = unitBound D.length D.length := by
  induction D with
  | nil => exact ⟨[],by simp [inside],by simp [fresh],by simp [CleanRows],rfl⟩
  | cons x D ih =>
    obtain ⟨nx,hd⟩ := List.nodup_cons.mp nd
    obtain ⟨q,hi,hf,hc,hl⟩ := ih hd
    let star := D.map (fun y => (x,y))
    refine ⟨star ++ q,?_,?_,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with e | e'
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
        exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy,fun (eq : x = y) => nx (eq.symm ▸ hy)⟩
      · obtain ⟨ha,hb,ne⟩ := hi _ e'
        exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,ne⟩
    · apply List.pairwise_append.mpr
      refine ⟨?_,hf,?_⟩
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp_of_mem _ hd
        intro y z _ hz yz
        constructor
        · exact fun eq => yz (congrArg Prod.snd eq)
        · intro eq
          have ex : x = z := congrArg Prod.fst eq
          exact nx (ex.symm ▸ hz)
      · intro e he f hf'
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
        obtain ⟨ha,hb,_⟩ := hi _ hf'
        constructor
        · intro eq
          have ex : x = f.1 := congrArg Prod.fst eq
          exact nx (ex.symm ▸ ha)
        · intro eq
          have ex : x = f.2 := congrArg Prod.fst eq
          exact nx (ex.symm ▸ hb)
    · intro u v hv uv path'
      apply List.mem_append.mpr
      by_cases ux : u = x
      · subst u
        have hv' := (List.mem_cons.mp hv).resolve_left uv.symm
        exact .inl (List.mem_map.mpr ⟨v,hv',rfl⟩)
      · have p := prefix_skip ux path'
        exact .inr (hc u v (prefix_target hi uv p) uv p)
    · rw [List.length_append,List.length_cons,hl,diagonal_bound,diagonal_bound,
        List.range_succ,List.sum_append,List.sum_singleton]
      simp [star,Nat.add_comm]

/-- Build a complete prefix, sending once from each vertex to every later
vertex. All nontrivial paths therefore have a corresponding direct edge. -/
theorem prefix_clique {D : List Nat} (nd : D.Nodup) :
    ∃ q : History, inside D q ∧ fresh q ∧ CleanRows q D ∧
      (D.map (Grouped.deg q)).sum = unitBound D.length D.length := by
  obtain ⟨q,hi,hf,hc,hl⟩ := prefix_edges nd
  exact ⟨q,hi,hf,hc,(prefix_deg_sum nd hi).trans hl⟩

end RA
