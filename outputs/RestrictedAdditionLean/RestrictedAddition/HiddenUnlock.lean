import RestrictedAddition.HiddenEdit

namespace RA

/-- A send from x which can carry x to v, with a later reception at v
and a descending chain back to x between the two operations.
The later reception need not be the one delivering x. -/
def pinned (x v : Nat) : History → Prop
  | [] => False
  | e :: es => pinned x v es ∨ (x = e.1 ∧ path e.2 v es ∧ via v x es.reverse)

private theorem via_end {v u z : Nat} {es fs : History}
    (a : via v u es) (b : path u z fs) : via v z (es ++ fs) := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rcases a with tail | ⟨eq,h⟩
    · exact .inl (ih tail)
    · exact .inr ⟨eq,Pair.join_path h b⟩

private theorem postpone {p q : History} {e : Edge} {i j : Nat}
    (no : ∀ f ∈ p, f.2 ≠ e.1) (h : path i j (p ++ e :: q)) :
    path i j (p ++ q) ∨ (i = e.1 ∧ path e.2 j q) := by
  induction p generalizing i with
  | nil => exact h
  | cons f p ih =>
    have tail := fun a ha => no a (List.mem_cons_of_mem f ha)
    rcases h with k | ⟨eq,k⟩
    · exact (ih tail k).imp_left Or.inl
    · exact .inl (.inr ⟨eq,(ih tail k).resolve_right (fun z => no f List.mem_cons_self z.1)⟩)

/-- Collect the receptions of v in the first part. An earlier edge into
the sender of any collected edge is collected as well. -/
private theorem pin_partition {es : History} {x v : Nat} (ne : x ≠ v)
    (na : (x,v) ∉ es) (no : ¬ pinned x v es) :
    ∃ p q : History, (p ++ q).Perm es ∧
      (∀ f ∈ p, via v f.2 es.reverse) ∧
      (∀ f ∈ q, f.2 ≠ v) ∧
      (∀ i j, path i j (p ++ q) → path i j es) ∧ ¬path x v p := by
  induction es with
  | nil => exact ⟨[],[],.refl _,by simp,by simp,fun _ _ h => h,ne⟩
  | cons e es ih =>
    obtain ⟨p,q,perm,hp,hq,paths,abs⟩ := ih
      (fun h => na (List.mem_cons_of_mem _ h)) (fun h => no (.inl h))
    rw [List.reverse_cons]
    have lift (f : Edge) (hf : f ∈ p) : via v f.2 (es.reverse ++ [e]) :=
      viaMono (List.sublist_append_left _ _) (hp f hf)
    by_cases r : v = e.2 ∨ via v e.1 es.reverse
    · refine ⟨e :: p,q,perm.cons e,?_,hq,?_,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · rcases r with eq | a
          · exact viaMono (List.sublist_append_right _ _) (.inr ⟨eq,eq⟩)
          · exact via_end a (pathOfEdge (by simp))
        · exact lift f h
      · intro i j h
        rcases h with k | ⟨eq,k⟩
        · exact .inl (paths _ _ k)
        · exact .inr ⟨eq,paths _ _ k⟩
      · intro k
        obtain ⟨eq,h⟩ := k.resolve_left abs
        rcases r with rev | late
        · exact na (List.mem_cons.mpr (.inl (Prod.ext eq rev)))
        · have early := paths _ _ (pathMono (List.sublist_append_left p q) h)
          exact no (.inr ⟨eq,early,eq.symm ▸ late⟩)
    · refine ⟨p,e :: q,List.perm_middle.trans (perm.cons e),lift,?_,?_,abs⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · exact fun eq => r (.inl eq.symm)
        · exact hq f h
      · intro i j h
        have away : ∀ f ∈ p, f.2 ≠ e.1 := fun f hf eq => r (.inr (eq ▸ hp f hf))
        rcases postpone away h with old | ⟨eq,k⟩
        · exact .inl (paths i j old)
        · exact .inr ⟨eq,paths _ _ (pathMono (List.sublist_append_right _ _) k)⟩

private theorem no_arrival {v : Nat} {p q : History} (no : ∀ e ∈ q, e.2 ≠ v)
    (x : Nat) (h : path x v (p ++ q)) : path x v p := by
  induction p generalizing x with
  | nil =>
    induction q generalizing x with
    | nil => exact h
    | cons e q ih =>
      have tail := fun f hf => no f (List.mem_cons_of_mem e hf)
      rcases h with t | ⟨_,t⟩
      · exact ih tail x t
      · exact (no e List.mem_cons_self (ih tail e.2 t)).elim
  | cons e p ih =>
    rcases h with t | ⟨eq,t⟩
    · exact .inl (ih _ t)
    · exact .inr ⟨eq,ih _ t⟩

/-- A hidden transfer without an interleaved return can be removed by
reordering alone. This also applies if the opposite edge is present. -/
theorem unpin_hidden {V : List Nat} {es : History} {x v : Nat}
    (hi : inside V es) (hf : fresh es) (ne : x ≠ v)
    (na : (x,v) ∉ es) (no : ¬pinned x v es) :
    ∃ fs : History, fs.Perm es ∧ inside V fs ∧ fresh fs ∧
      (∀ i j, path i j fs → path i j es) ∧ ¬path x v fs := by
  obtain ⟨p,q,perm,_,hq,paths,abs⟩ := pin_partition ne na no
  refine ⟨_,perm,fun e he => hi e (perm.mem_iff.mp he),?_,paths,fun h => abs (no_arrival hq x h)⟩
  apply perm.symm.pairwise hf
  intro e f h
  exact ⟨Ne.symm h.1,fun eq => h.2 (congrArg Prod.swap eq.symm)⟩

end RA
