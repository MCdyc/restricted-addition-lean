import RestrictedAddition.Temporal

/-!
If all unordered pairs of a set of at least two vertices are used, then
the sum of their initial values is at most K.  A chronological argument
keeps a list of active vertices.  When two of them meet, the sender is
removed, and the sum on the active list does not decrease.
-/

namespace RA

private theorem step_ge (a : State) (e : Edge) (x : Nat) :
    a x ≤ step a e x := by
  unfold step
  split
  · subst x; omega
  · exact Nat.le_refl _

private theorem step_sum_ge (V : List Nat) (a : State) (e : Edge) :
    (V.map a).sum ≤ (V.map (step a e)).sum := by
  induction V with
  | nil => simp
  | cons x V ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (step_ge a e x) ih

private theorem split_sum {V : List Nat} {x : Nat} (hx : x ∈ V) (a : State) :
    (V.map a).sum = a x + ((V.erase x).map a).sum := by
  simpa only [List.map_cons, List.sum_cons] using
    ((List.perm_cons_erase hx).map a).sum_nat

private theorem sum_one {V : List Nat} {x : Nat} (hx : x ∈ V) (h : V.length < 2)
    (a : State) : (V.map a).sum = a x := by
  rw [split_sum hx]
  have he : V.erase x = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_erase_of_mem hx]
    omega
  simp [he]

private theorem active_bound {es : History} {K : Nat} {V : List Nat} {a : State}
    (hn : V.Nodup)
    (hb : V.length < 2 → (V.map a).sum ≤ K)
    (hs : safe K a es)
    (hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj es x y) :
    (V.map a).sum ≤ K := by
  induction es generalizing V a with
  | nil =>
    apply hb
    match V with
    | [] | [_] => simp
    | x :: y :: _ =>
      have hxy : x ≠ y := fun eq => (List.nodup_cons.mp hn).1 (by simp [eq])
      have h := hc x (by simp) y (by simp) hxy
      simp [adj] at h
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [safe] at hs
    by_cases hp : x ∈ V ∧ y ∈ V ∧ x ≠ y
    · obtain ⟨hx, hy, hxy⟩ := hp
      have hy' := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
      have hs' : (V.map a).sum ≤ ((V.erase x).map (step a (x,y))).sum := by
        rw [split_sum hx, split_sum hy' a, split_sum hy' (step a (x,y))]
        have h := step_sum_ge ((V.erase x).erase y) a (x,y)
        have eq : step a (x,y) y = a x + a y := by simp [step]
        rw [eq]
        omega
      refine Nat.le_trans hs' (ih (List.Nodup.erase x hn) ?_ hs.2 ?_)
      · intro h
        rw [sum_one hy' h]
        simpa only [step, ite_true] using hs.1
      · intro u hu v hv huv
        have h := hc u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) huv
        have hu' : u ≠ x := by intro he; subst u; exact hn.not_mem_erase hu
        have hv' : v ≠ x := by intro he; subst v; exact hn.not_mem_erase hv
        simpa [adj, hu', hv'] using h
    · by_cases h : V.length < 2
      · exact hb h
      refine Nat.le_trans (step_sum_ge V a (x,y)) (ih hn (fun hl => (h hl).elim) hs.2 ?_)
      intro u hu v hv huv
      have hh := hc u hu v hv huv
      simp only [adj, List.mem_cons, Prod.mk.injEq] at hh
      rcases hh with (⟨rfl,rfl⟩ | h₁) | (⟨rfl,rfl⟩ | h₂)
      · exact (hp ⟨hu,hv,huv⟩).elim
      · exact Or.inl h₁
      · exact (hp ⟨hv,hu,Ne.symm huv⟩).elim
      · exact Or.inr h₂

/-- The active vertices may be just a subset of all the indices. -/
theorem subclique_bound {V : List Nat} {es : History} {K : Nat} {a : State}
    (hn : V.Nodup) (h2 : 2 ≤ V.length) (hs : safe K a es)
    (hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj es x y) :
    (V.map a).sum ≤ K :=
  active_bound hn (fun h => (Nat.not_lt.mpr h2 h).elim) hs hc

/-- An entirely paired list of at least two distinct vertices fits the budget. -/
theorem clique_bound {V : List Nat} {es : History} {K : Nat} {a : State}
    (hn : V.Nodup) (h2 : 2 ≤ V.length) (hl : Legal V K a es)
    (hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj es x y) :
    (V.map a).sum ≤ K :=
  subclique_bound hn h2 hl.2.2 hc

private def key (e : Edge) : Edge :=
  if e.1 ≤ e.2 then e else e.swap

private theorem key_swap (x y : Nat) : key (x,y) = key (y,x) := by
  simp only [key, Prod.swap_prod_mk]
  split <;> split <;> simp <;> omega

private def pairList : List Nat → History
  | [] => []
  | i :: V => V.map (fun j => key (i,j)) ++ pairList V

private theorem key_mem {V : List Nat} {x y : Nat}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) : key (x,y) ∈ pairList V := by
  induction V with
  | nil => simp at hx
  | cons z V ih =>
    rw [pairList, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Or.inl (List.mem_map.mpr ⟨y, (List.mem_cons.mp hy).resolve_left hxy.symm, rfl⟩)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl (List.mem_map.mpr ⟨x, hxt, key_swap _ _⟩)
    · exact Or.inr (ih hxt hy)

theorem diagonal_bound (n : Nat) : unitBound n n = (List.range n).sum := by
  unfold unitBound
  have hm : (List.range n).map (fun i => min i (n - 1)) = (List.range n).map id := by
    apply List.map_congr_left
    intro i hi
    exact Nat.min_eq_left (by have := List.mem_range.mp hi; omega)
  rw [hm, List.map_id_fun]; rfl

private theorem pairList_length (V : List Nat) :
    (pairList V).length = (List.range V.length).sum := by
  induction V with
  | nil => simp [pairList]
  | cons i V ih =>
    simp only [pairList, List.length_cons, List.length_append, List.length_map, ih,
      List.range_succ, List.sum_append, List.sum_singleton, Nat.add_comm]

/-- Counting unordered pairs, regardless of the input values. -/
theorem pair_bound {V : List Nat} {es : History}
    (_hn : V.Nodup) (hi : inside V es) (hf : fresh es) :
    es.length ≤ unitBound V.length V.length := by
  have hd : (es.map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp _ hf
    intro e f h
    simp only [key]
    split <;> split
    · exact h.1
    · exact h.2
    · intro he
      exact h.2 (by rw [← he]; rfl)
    · intro he
      exact h.1 (congrArg Prod.swap he)
  have hsub : es.map key ⊆ pairList V := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hx,hy,hxy⟩ := hi e he
    exact key_mem hx hy hxy
  rw [diagonal_bound, ← pairList_length, ← List.length_map (f := key) (as := es)]
  exact hd.length_le_of_subset hsub

/-- If the count reaches the total number of pairs, every pair has been used. -/
theorem complete_of_length {V : List Nat} {es : History}
    (hn : V.Nodup) (hi : inside V es) (hf : fresh es)
    (hl : unitBound V.length V.length ≤ es.length) :
    ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj es x y := by
  intro x hx y hy hxy
  apply Classical.byContradiction
  intro hnxy
  have hi' : inside V ((x,y) :: es) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hx,hy,hxy⟩
    · exact hi e h
  have hf' : fresh ((x,y) :: es) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, hf⟩
    intro e he
    constructor
    · intro h; exact hnxy (Or.inl (h.symm ▸ he))
    · intro h
      have eq : (y,x) = e := congrArg Prod.swap h
      exact hnxy (Or.inr (eq.symm ▸ he))
  have hh := pair_bound hn hi' hf'
  rw [List.length_cons] at hh
  omega

end RA
