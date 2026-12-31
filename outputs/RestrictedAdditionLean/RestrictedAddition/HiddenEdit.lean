import RestrictedAddition.Overflow

namespace RA

/-- Move an operation behind a prefix that sends no label to its source.
Any path through this operation must start at that source. -/
private theorem edit_middle {p q : History} {e : Edge} {i j : Nat}
    (no : ∀ f ∈ p, f.2 ≠ e.1) (h : path i j (p ++ e :: q)) :
    path i j (p ++ q) ∨ (i = e.1 ∧ path e.2 j q) := by
  induction p generalizing i with
  | nil => exact h
  | cons f p ih =>
    have tail := fun a ha => no a (List.mem_cons_of_mem f ha)
    rcases h with k | ⟨eq,k⟩
    · exact (ih tail k).imp_left Or.inl
    · exact .inl (.inr ⟨eq,(ih tail k).resolve_right (fun z => no f List.mem_cons_self z.1)⟩)

/-- Gather all sends by v and their dependencies in a prefix. Read the
history backwards. A transfer joins the prefix if its source has already
been reached from v on that backwards scan. No increasing path is added. -/
theorem reverse_partition (v : Nat) (es : History) :
    ∃ p q : History, (p ++ q).Perm es ∧
      (∀ f ∈ p, path v f.2 es.reverse) ∧
      (∀ f ∈ q, f.1 ≠ v) ∧
      ∀ i j, path i j (p ++ q) → path i j es := by
  induction es with
  | nil => exact ⟨[],[],.refl _,by simp,by simp,fun _ _ h => h⟩
  | cons e es ih =>
    obtain ⟨p,q,perm,hp,hq,paths⟩ := ih
    rw [List.reverse_cons]
    have lift (f : Edge) (hf : f ∈ p) : path v f.2 (es.reverse ++ [e]) :=
      pathMono (List.sublist_append_left _ _) (hp f hf)
    by_cases r : path v e.1 es.reverse
    · refine ⟨e :: p,q,perm.cons e,?_,hq,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · exact Pair.join_path r (pathOfEdge (by simp))
        · exact lift f h
      · intro i j h
        rcases h with k | ⟨eq,k⟩
        · exact .inl (paths _ _ k)
        · exact .inr ⟨eq,paths _ _ k⟩
    · refine ⟨p,e :: q,List.perm_middle.trans (perm.cons e),lift,?_,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · intro eq
          apply r
          rw [eq]
          exact pathRefl _ _
        · exact hq f h
      · intro i j h
        have no : ∀ f ∈ p, f.2 ≠ e.1 := fun f hf eq => r (eq ▸ hp f hf)
        rcases edit_middle no h with old | ⟨eq,k⟩
        · exact .inl (paths _ _ old)
        · exact .inr ⟨eq,paths _ _ (pathMono (List.sublist_append_right _ _) k)⟩

private theorem edit_no_out {q : History} {v j : Nat}
    (no : ∀ f ∈ q, f.1 ≠ v) (h : path v j q) : j = v := by
  induction q with
  | nil => exact Eq.symm h
  | cons f q ih =>
    apply ih (fun e he => no e (List.mem_cons_of_mem f he))
    exact h.resolve_right (fun z => no f List.mem_cons_self z.1.symm)

/-- When v cannot reach x in decreasing time order, an unused transfer
x → v can be inserted so that no other label is newly known anywhere. -/
theorem insert_of_no_reverse {V : List Nat} {es : History} {x v : Nat}
    (hi : inside V es) (hf : fresh es) (hx : x ∈ V) (hv : v ∈ V)
    (ne : x ≠ v) (na : ¬adj es x v) (nr : ¬path v x es.reverse) :
    ∃ fs : History, fs.Perm ((x,v)::es) ∧ inside V fs ∧ fresh fs ∧
      ∀ i j, path i j fs → path i j es ∨ (i=x ∧ j=v) := by
  obtain ⟨p,q,perm,hp,hq,paths⟩ := reverse_partition v es
  have pp : (p ++ (x,v) :: q).Perm ((x,v) :: es) :=
    List.perm_middle.trans (perm.cons _)
  refine ⟨_,pp,?_,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp (pp.mem_iff.mp he) with rfl | m
    · exact ⟨hx,hv,ne⟩
    · exact hi _ m
  · have added : fresh ((x,v) :: es) := by
      refine List.pairwise_cons.mpr ⟨?_,hf⟩
      intro e he
      refine ⟨fun eq => na (.inl (eq.symm ▸ he)),?_⟩
      intro eq
      have rev : (v,x) = e := congrArg Prod.swap eq
      exact na (.inr (rev.symm ▸ he))
    apply pp.symm.pairwise added
    intro e f h
    exact ⟨Ne.symm h.1,fun eq => h.2 (congrArg Prod.swap eq.symm)⟩
  · intro i j h
    have no : ∀ e ∈ p, e.2 ≠ x := fun e he eq => nr (eq ▸ hp e he)
    rcases edit_middle no h with old | ⟨eq,k⟩
    · exact .inl (paths i j old)
    · exact .inr ⟨eq,edit_no_out hq k⟩

/-- Every row except v can only lose labels, and v gains at most x. -/
theorem insert_width {V : List Nat} {es fs : History} {x v : Nat}
    (nd : V.Nodup)
    (step : ∀ i j, path i j fs → path i j es ∨ (i=x ∧ j=v)) (j : Nat) :
    width V fs j ≤ width V es j + (if j = v then 1 else 0) := by
  unfold width
  by_cases h : j = v
  · rw [ite_eq_left h,← List.length_cons (a:=x)]
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro i hi
    obtain ⟨hv,p⟩ := List.mem_filter.mp hi
    rcases step i j ((reaches_spec _ _ _).mp p) with old | ⟨eq,_⟩
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hv,(reaches_spec _ _ _).mpr old⟩)
    · exact List.mem_cons.mpr (.inl eq)
  · rw [ite_eq_right h,Nat.add_zero]
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro i hi
    obtain ⟨hv,p⟩ := List.mem_filter.mp hi
    have old := (step i j ((reaches_spec _ _ _).mp p)).resolve_right (fun e => h e.2)
    exact List.mem_filter.mpr ⟨hv,(reaches_spec _ _ _).mpr old⟩

theorem insert_overflow {V : List Nat} {es fs : History} {x v h : Nat}
    (nd : V.Nodup)
    (step : ∀ i j, path i j fs → path i j es ∨ (i=x ∧ j=v)) :
    rowOverflow V fs h ≤ rowOverflow V es h + 1 := by
  have aux (L : List Nat) (nl : L.Nodup) :
      (L.map (fun j => width V fs j - h)).sum ≤
        (L.map (fun j => width V es j - h)).sum + (if v ∈ L then 1 else 0) := by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨abs,rest⟩ := List.nodup_cons.mp nl
      have tail := ih rest
      have head := insert_width nd step j
      simp only [List.map_cons,List.sum_cons]
      by_cases eq : j = v
      · subst j
        simp [abs] at head tail ⊢
        omega
      · simp only [List.mem_cons,Ne.symm eq,false_or,ite_eq_right eq] at head ⊢
        omega
  unfold rowOverflow
  exact Nat.le_trans (aux V nd) (Nat.add_le_add_left (by split <;> omega) _)

end RA
