import RestrictedAddition.RowDefs

namespace RA.Rows

private theorem transmit {x a b : Nat} {es : History} (h : path x a es) :
    path x b (es ++ [(a,b)]) := by
  induction es generalizing x with
  | nil => exact Or.inr ⟨h, pathRefl _ _⟩
  | cons e es ih =>
    rw [path] at h
    exact h.imp ih (fun p => ⟨p.1, ih p.2⟩)

private theorem noReverse {es : History} (hf : fresh es) {x y : Nat}
    (hne : x ≠ y) (h : (x,y) ∈ es) : (y,x) ∉ es := by
  intro hr
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hf
    rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp hr with hr | hr
    · exact hne (congrArg Prod.fst (h.trans hr.symm))
    · exact (hp _ hr).2 h.symm
    · exact (hp _ h).2 hr.symm
    · exact ih ht h hr

/-- The last transfer guarantees that a and b reach b. At most one other
    vertex can do so. -/
private theorem third_unique {n a b x t : Nat} {es : History}
    (hg : Good n (es ++ [(a,b)])) (hxa : x ≠ a) (hxb : x ≠ b)
    (px : path x b (es ++ [(a,b)])) (pt : path t b (es ++ [(a,b)]))
    (hta : t ≠ a) (htb : t ≠ b) : t = x := by
  apply Classical.byContradiction
  intro htx
  have hab : a < n ∧ b < n ∧ a ≠ b := by simpa using hg.1 (a,b) (by simp)
  obtain ⟨S,hc,h3⟩ := hg.2.2 b hab.2.1
  have hnd : [t,x,a,b].Nodup := by simp [htx,hta,htb,hxa,hxb,hab.2.2]
  have hsub : [t,x,a,b] ⊆ S := by
    simp [List.cons_subset,hc t pt,hc x px,hc a (pathOfEdge (by simp)),hc b (pathRefl _ _)]
  have := hnd.length_le_of_subset hsub
  simp only [List.length_cons,List.length_nil] at this
  omega

/-- A sender that already received a transfer has exactly one incoming edge.
    Its predecessor can introduce at most one more vertex, namely b itself. -/
theorem active_send {n a b : Nat} {es : History}
    (hg : Good n (es ++ [(a,b)])) (ha : ¬ EmptyRow n es a) :
    ∃ x, Single n es a x ∧ Stale (es ++ [(a,b)]) b a x ∧
      (∀ t, Stale es a x t → t = b) := by
  have hab : a < n ∧ b < n ∧ a ≠ b := by simpa using hg.1 (a,b) (by simp)
  have ex : ∃ x, (x,a) ∈ es := by
    apply Classical.byContradiction
    intro hn
    exact ha ⟨hab.1, fun x hx => hn ⟨x,hx⟩⟩
  obtain ⟨x,hx⟩ := ex
  have diff (u : Nat) (hu : (u,a) ∈ es) : u ≠ a ∧ u ≠ b := by
    refine ⟨(hg.1 _ (List.mem_append.mpr (.inl hu))).2.2, ?_⟩
    intro eq
    subst u
    exact (List.pairwise_append.mp hg.2.1).2.2 _ hu (a,b) (by simp) |>.2 rfl
  obtain ⟨hxa,hxb⟩ := diff _ hx
  have px := transmit (b := b) (pathOfEdge hx)
  refine ⟨x, ⟨hab.1,hx,?_⟩, ⟨hxb,hxa,List.mem_append.mpr (.inl hx),px⟩, ?_⟩
  · intro u hu
    exact third_unique hg hxa hxb px (transmit (pathOfEdge hu)) (diff _ hu).1 (diff _ hu).2
  · intro t ht
    apply Classical.byContradiction
    intro htb
    exact ht.2.1 (third_unique hg hxa hxb px (transmit ht.2.2.2) ht.1 htb)

private theorem prior_sender {n a b x : Nat} {es : History}
    (hg : Good n (es ++ [(a,b)])) (hb : Single n es b x) :
    x ≠ a ∧ x ≠ b ∧ path x b (es ++ [(a,b)]) := by
  have hx : (x,b) ∈ es ++ [(a,b)] := List.mem_append.mpr (.inl hb.2.1)
  refine ⟨?_, (hg.1 _ hx).2.2, pathOfEdge hx⟩
  intro eq
  subst x
  exact (List.pairwise_append.mp hg.2.1).2.2 _ hb.2.1 (a,b) (by simp) |>.1 rfl

theorem stale_forces {n a b x t : Nat} {es : History}
    (hg : Good n (es ++ [(a,b)])) (hb : Single n es b x)
    (ht : Stale es b x t) : t = a := by
  obtain ⟨hxa,hxb,px⟩ := prior_sender hg hb
  apply Classical.byContradiction
  intro hta
  have pt := pathMono (List.sublist_append_left es [(a,b)]) ht.2.2.2
  exact ht.2.1 (third_unique hg hxa hxb px pt hta ht.1)

/-- If both endpoints have received a transfer, they have the same unique
    predecessor and neither received any earlier predecessor through it. -/
theorem second_send {n a b x : Nat} {es : History}
    (hg : Good n (es ++ [(a,b)])) (ha : ¬ EmptyRow n es a)
    (hb : Single n es b x) :
    Single n es a x ∧ (∀ t, ¬ Stale es b x t) ∧ (∀ t, ¬ Stale es a x t) := by
  obtain ⟨hxa,hxb,px⟩ := prior_sender hg hb
  obtain ⟨u,hu,hs,ht⟩ := active_send hg ha
  have eq := third_unique hg hxa hxb px hs.2.2.2 hs.2.1 hs.1
  subst u
  have hf : fresh es := (List.pairwise_append.mp hg.2.1).1
  refine ⟨hu,?_,?_⟩
  · intro t h
    have := stale_forces hg hb h
    subst t
    exact noReverse hf hxa hu.2.1 h.2.2.1
  · intro t h
    have := ht t h
    subst t
    exact noReverse hf hxb hb.2.1 h.2.2.1

end RA.Rows

