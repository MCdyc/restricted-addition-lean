import RestrictedAddition.Temporal

namespace RA

/-! The cut removes a positive summand at a skipped reception. A strict
difference propagates along *any* later path in the original run, even
if one of the edges of that path is itself skipped. -/

private theorem via_path {x y : Nat} {es : History}
    (h : via x y es) : path x y es := by
  induction es with
  | nil => exact False.elim h
  | cons e es ih =>
    rw [via] at h
    rcases h with h | ⟨_, h⟩
    · exact Or.inl (ih h)
    · exact Or.inl h

private theorem cut_strict {v y : Nat} {N : Nat → Bool} {es : History}
    {a b : State} {seen : List Nat}
    (hy : y ≠ v) (ha : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ a i)
    (cause : (∃ x, (x = v ∨ b x < a x) ∧ path x y es) ∨
      (∃ x, N x = false ∧ x ∉ seen ∧ via x y es)) :
    run b (cut v N seen es) y < run a es y := by
  induction es generalizing a b seen with
  | nil =>
    rcases cause with ⟨x, h, hp⟩ | ⟨_, _, _, h⟩
    · have : x = y := hp
      subst x
      exact h.resolve_left hy
    · exact False.elim h
  | cons e es ih =>
    let drop := e.1 = v ∨ e.2 = v ∨ (N e.2 = false ∧ e.2 ∉ seen)
    let b' := if drop then b else step b e
    have ha' (i) : 0 < step a e i := by
      simp only [step]
      split
      · exact Nat.add_pos_left (ha _) _
      · exact ha i
    have hb' (i) : b' i ≤ step a e i := by
      have := hb i
      have := hb e.1
      have := hb e.2
      by_cases hd : drop <;> simp only [b', hd, step, ite_true, ite_false] <;>
        split <;> subst_vars <;> omega
    have removed (hd : drop) : b' e.2 < step a e e.2 := by
      simp only [b', ite_eq_left hd, step, ite_true]
      have := ha e.1
      have := hb e.2
      omega
    have persist (x) (hx : b x < a x) : b' x < step a e x := by
      by_cases h : x = e.2
      · subst x
        have := hb e.1
        by_cases hd : drop <;> simp [b', hd, step] <;> omega
      · by_cases hd : drop <;> simp [b', hd, step, h, hx]
    have transmit (hx : e.1 = v ∨ b e.1 < a e.1) :
        b' e.2 < step a e e.2 := by
      by_cases h : drop
      · exact removed h
      · have := hb e.2
        have : b e.1 < a e.1 := hx.resolve_left (fun he => h (Or.inl he))
        simp only [b', ite_eq_right h, step, ite_true]
        omega
    have eq : run b (cut v N seen (e :: es)) = run b' (cut v N (e.2 :: seen) es) := by
      by_cases h : drop
      · simp only [b', ite_eq_left h]
        unfold drop at h
        simp only [cut, ite_eq_left h]
      · simp only [b', ite_eq_right h]
        unfold drop at h
        simp only [cut, ite_eq_right h, run, List.foldl_cons]
    rw [eq]
    apply ih ha' hb'
    rcases cause with ⟨x, hx, hp⟩ | ⟨x, hn, hu, hv⟩
    · rw [path] at hp
      rcases hp with hp | ⟨rfl, hp⟩
      · exact Or.inl ⟨x, hx.imp_right (persist x), hp⟩
      · exact Or.inl ⟨e.2, Or.inr (transmit hx), hp⟩
    · by_cases ht : x = e.2
      · subst x
        have hd : drop := Or.inr (Or.inr ⟨hn, hu⟩)
        have hp : path e.2 y es := by
          rw [via] at hv
          exact hv.elim via_path And.right
        exact Or.inl ⟨e.2, Or.inr (removed hd), hp⟩
      · rw [via] at hv
        exact Or.inr ⟨x, hn, by simp [ht, hu], hv.resolve_right (fun r => ht r.1)⟩

private theorem path_self_cut (y : Nat) (es : History) : path y y es := by
  induction es with
  | nil => exact rfl
  | cons e es ih => exact Or.inl ih

private theorem received_via {x : Nat} {es : History}
    (h : Received x es) : via x x es := by
  induction es with
  | nil => simp [Received] at h
  | cons e es ih =>
    obtain ⟨f, hf, hx⟩ := h
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Or.inr ⟨hx.symm, path_self_cut x es⟩
    · exact Or.inl (ih ⟨f, hf, hx⟩)

private theorem direct_path {x y : Nat} {es : History}
    (h : (x, y) ∈ es) : path x y es := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr ⟨rfl, path_self_cut y es⟩
    · exact Or.inl (ih h)

/-- At a pivot without incoming blocking edges, every other row that
received at least one addition loses at least one unit. -/
theorem prune_loss_pos {a : State} {es : History} {v y : Nat}
    (ha : ∀ i, 0 < a i)
    (hn : ∀ x, ¬ block es x v) (h : Received y es) (hy : y ≠ v) :
    run a (prune v es) y < run a es y := by
  unfold prune
  apply cut_strict hy ha (fun i => Nat.le_refl (a i))
  by_cases hp : path v y es
  · exact Or.inl ⟨v, Or.inl rfl, hp⟩
  right
  suffices ∃ z, ¬ adj es z v ∧ via z y es by
    obtain ⟨z, hz, hzy⟩ := this
    exact ⟨z, by simpa [adj] using hz, by simp, hzy⟩
  by_cases ha : adj es y v
  · apply Classical.byContradiction
    intro hf
    apply hn y
    refine ⟨ha.resolve_right (fun h' => hp (direct_path h')), hp, ?_⟩
    intro z hz
    apply Classical.byContradiction
    intro h'
    exact hf ⟨z, h', hz⟩
  · exact ⟨y, ha, received_via h⟩

theorem prune_loss {es : History} {v y : Nat}
    (hn : ∀ x, ¬ block es x v) (h : Received y es) (hy : y ≠ v) :
    run (fun _ => 1) (prune v es) y < run (fun _ => 1) es y :=
  prune_loss_pos (fun _ => Nat.zero_lt_one) hn h hy

end RA
