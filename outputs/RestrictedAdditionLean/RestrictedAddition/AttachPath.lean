import RestrictedAddition.AllocationBound

namespace RA

private theorem attach_split {g f : History} {x i : Nat} (h : path x i (g++f)) :
    ∃ y, path x y g ∧ path y i f := by
  induction g generalizing x with
  | nil => exact ⟨x,rfl,h⟩
  | cons e g ih =>
    rw [List.cons_append,path] at h
    rcases h with h | ⟨hx,h⟩
    · obtain ⟨y,p,q⟩ := ih h
      exact ⟨y,.inl p,q⟩
    · obtain ⟨y,p,q⟩ := ih h
      exact ⟨y,.inr ⟨hx,p⟩,q⟩

private theorem internal_path {V : List Nat} {es : History} {x i : Nat}
    (ins : inside V es) (h : path x i es) : x = i ∨ x ∈ V ∧ i ∈ V := by
  induction es generalizing x with
  | nil => exact .inl h
  | cons e es ih =>
    have tail := fun z hz => ins z (List.mem_cons_of_mem e hz)
    rcases h with h | ⟨rfl,h⟩
    · exact ih tail h
    obtain ⟨src,dst,_⟩ := ins e List.mem_cons_self
    exact .inr ⟨src,(ih tail h).elim (fun eq => eq ▸ dst) And.right⟩

variable {D B : List Nat} {g f q : History}

private theorem attach_hop (nd : (D++B).Nodup)
    (fx : ∀ e ∈ f, e.1 ∈ D ∧ e.2 ∈ B) {x i : Nat} (h : path x i f) :
    x = i ∨ (x,i) ∈ f := by
  induction f generalizing x with
  | nil => exact .inl h
  | cons e f ih =>
    have tail := fun z hz => fx z (List.mem_cons_of_mem e hz)
    rcases h with h | ⟨hx,h⟩
    · exact (ih tail h).imp_right (List.mem_cons_of_mem e)
    rcases ih tail h with eq | send
    · exact .inr (List.mem_cons.mpr (.inl (Prod.ext hx eq.symm)))
    · exact ((List.nodup_append.mp nd).2.2 _ (tail _ send).1 _
        (fx _ List.mem_cons_self).2 rfl).elim

/-- A path ending in the block either stays in its internal history or
uses a single direct transfer from the prefix. -/
theorem attach_to_block (nd : (D++B).Nodup) (gi : inside B g)
    (fx : ∀ e ∈ f, e.1 ∈ D ∧ e.2 ∈ B) (qi : inside D q)
    {i x : Nat} (hi : i ∈ B) (h : path x i (g++f++q)) :
    path x i g ∨ (x,i) ∈ f := by
  have dis := (List.nodup_append.mp nd).2.2
  obtain ⟨z,gf,zq⟩ := attach_split h
  have zi := (internal_path qi zq).resolve_right (fun k => dis i k.2 i hi rfl)
  subst z
  obtain ⟨y,pg,pf⟩ := attach_split gf
  rcases attach_hop nd fx pf with rfl | edge
  · exact .inl pg
  have xy := (internal_path gi pg).resolve_right (fun k => dis y (fx _ edge).1 y k.2 rfl)
  exact .inr (xy.symm ▸ edge)

/-- Prefix receivers gain labels only from the final prefix history. -/
theorem attach_to_prefix (nd : (D++B).Nodup) (gi : inside B g)
    (fx : ∀ e ∈ f, e.1 ∈ D ∧ e.2 ∈ B) (qi : inside D q)
    {i x : Nat} (hi : i ∈ D) (h : path x i (g++f++q)) :
    path x i q := by
  have dis := (List.nodup_append.mp nd).2.2
  obtain ⟨z,gf,zq⟩ := attach_split h
  have zd : z ∈ D := (internal_path qi zq).elim (fun eq => eq.symm ▸ hi) And.left
  obtain ⟨y,pg,pf⟩ := attach_split gf
  have yz := (attach_hop nd fx pf).resolve_right (fun e => dis z zd z (fx _ e).2 rfl)
  subst y
  have xz := (internal_path gi pg).resolve_right (fun k => dis z zd z k.2 rfl)
  exact xz.symm ▸ zq

end RA
