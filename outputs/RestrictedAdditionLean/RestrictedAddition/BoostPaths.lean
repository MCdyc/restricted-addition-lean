import RestrictedAddition.BridgeDefs

namespace RA

private theorem splitPath {x y : Nat} {as bs : History} (h : path x y (as ++ bs)) :
    ∃ z, path x z as ∧ path z y bs := by
  induction as generalizing x with
  | nil => exact ⟨x, rfl, h⟩
  | cons e as ih =>
    rw [List.cons_append, path] at h
    rcases h with h | ⟨hx, h⟩
    · obtain ⟨z,p,q⟩ := ih h
      exact ⟨z, Or.inl p, q⟩
    · obtain ⟨z,p,q⟩ := ih h
      exact ⟨z, Or.inr ⟨hx,p⟩, q⟩

private theorem oneHop {x y : Nat} {es : History}
    (disjoint : ∀ e ∈ es, ∀ f ∈ es, e.2 ≠ f.1) (h : path x y es) :
    x = y ∨ (x,y) ∈ es := by
  induction es generalizing x with
  | nil => exact Or.inl h
  | cons e es ih =>
    have tail := fun a ha b hb =>
      disjoint a (List.mem_cons_of_mem e ha) b (List.mem_cons_of_mem e hb)
    rw [path] at h
    rcases h with h | ⟨hx,h⟩
    · exact (ih tail h).imp_right (List.mem_cons_of_mem e)
    · rcases ih tail h with eq | hf
      · exact Or.inr (List.mem_cons.mpr (Or.inl (Prod.ext hx eq.symm)))
      · exact False.elim (disjoint e (by simp) _ (List.mem_cons_of_mem e hf) rfl)

private theorem boostEdge {n m K : Nat} {a : State} {e : Edge}
    (he : e ∈ boost n m K a) :
    e.2 < n ∧ m ≤ e.2 ∧ ∃ j, j < extra m K a e.2 ∧ e.1 = n + j := by
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have lj := List.mem_range.mp hj
  refine ⟨List.mem_range.mp hi, ?_, j, lj, rfl⟩
  exact Nat.le_of_not_lt (fun h => by simp [extra, h] at lj)

private theorem floodEdge {n m : Nat} {e : Edge} (he : e ∈ flood n m) :
    e.1 < m - 1 ∧ n ≤ e.2 := by
  obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  exact ⟨List.mem_range.mp hi, Nat.le_add_right _ _⟩

/-- The two preparatory phases have no two-edge time-respecting path. -/
private theorem preparatory {n m K : Nat} {a : State} {x y : Nat}
    (hm : m ≤ n) (h : path x y (boost n m K a ++ flood n m)) :
    x = y ∨ (x,y) ∈ boost n m K a ∨ (x,y) ∈ flood n m := by
  obtain ⟨z, p, q⟩ := splitPath h
  have db : ∀ e ∈ boost n m K a, ∀ f ∈ boost n m K a, e.2 ≠ f.1 := by
    intro e he f hf
    have := (boostEdge he).1
    obtain ⟨j, _, h⟩ := (boostEdge hf).2.2
    omega
  have df : ∀ e ∈ flood n m, ∀ f ∈ flood n m, e.2 ≠ f.1 := by
    intro e he f hf
    have := (floodEdge he).2
    have := (floodEdge hf).1
    omega
  rcases oneHop db p with rfl | hp
  · exact (oneHop df q).imp_right Or.inr
  rcases oneHop df q with rfl | hq
  · exact Or.inr (Or.inl hp)
  have h₁ : m ≤ z := (boostEdge hp).2.1
  have h₂ : z < m - 1 := (floodEdge hq).1
  omega

private theorem originalPath {n : Nat} {es : History} {x y : Nat}
    (hi : inside (List.range n) es) (h : path x y es) :
    x = y ∨ (x < n ∧ y < n) := by
  induction es generalizing x with
  | nil => exact Or.inl h
  | cons e es ih =>
    have tail : inside (List.range n) es :=
      fun f hf => hi _ (List.mem_cons_of_mem e hf)
    rw [path] at h
    rcases h with h | ⟨hx,h⟩
    · exact ih tail h
    have he := hi e (by simp)
    right
    refine ⟨hx.symm ▸ List.mem_range.mp he.1, ?_⟩
    rcases ih tail h with rfl | h'
    · exact List.mem_range.mp he.2.1
    · exact h'.2

/-- At an original target, every extra source arrived through a helper
attached to an original source of that target. -/
theorem expanded_paths {n m K : Nat} {a : State} {es : History}
    (hm : m ≤ n) (hi : inside (List.range n) es) {x y : Nat}
    (hy : y < n) (h : path x y (expanded n m K a es)) :
    path x y es ∨ ∃ z j, z < n ∧ path z y es ∧ j < extra m K a z ∧ x = n + j := by
  unfold expanded at h
  obtain ⟨z,p,q⟩ := splitPath h
  have hz : z < n := (originalPath hi q).elim (fun eq => eq.symm ▸ hy) And.left
  rcases preparatory hm p with rfl | hb | hf
  · exact Or.inl q
  · obtain ⟨j, hj, hx⟩ := (boostEdge hb).2.2
    exact Or.inr ⟨z,j,hz,q,hj,hx⟩
  · exact False.elim (Nat.not_le_of_lt hz (floodEdge hf).2)

/-- A helper can only know itself and the first m-1 original labels. -/
theorem expanded_aux {n m K : Nat} {a : State} {es : History}
    (hm : m ≤ n) (hi : inside (List.range n) es) {x y : Nat}
    (hy : n ≤ y) (h : path x y (expanded n m K a es)) :
    x = y ∨ x < m - 1 := by
  unfold expanded at h
  obtain ⟨z,p,q⟩ := splitPath h
  have eq := (originalPath hi q).resolve_right (fun hl => Nat.not_lt_of_ge hy hl.2)
  subst z
  rcases preparatory hm p with hxy | hb | hf
  · exact Or.inl hxy
  · exact False.elim (Nat.not_lt_of_ge hy (boostEdge hb).1)
  · exact Or.inr (floodEdge hf).1

end RA
