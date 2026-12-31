import RestrictedAddition.MatchingDefs

namespace RA

private theorem count_choices (M : History) : (choices M).length = 2^M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    simp only [choices,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

/-- A choice survives only if both its head and all remaining entries pass p. -/
private theorem count_head (L : List (List Nat)) (a : Nat) (p : Nat → Bool) :
    ((L.map (a :: ·)).filter (·.all p)).length =
      if p a then (L.filter (·.all p)).length else 0 := by
  rw [List.filter_map, List.length_map]
  cases h : p a <;> simp [Function.comp_def, h]

/-- Per edge, the number of available endpoints is at most half of two
    raised to that number. Multiply this inequality over the matching. -/
private theorem count_eligible (M : History) (p : Nat → Bool) :
    ((choices M).filter (·.all p)).length * 2^M.length ≤
      2^((ends M).filter p).length := by
  induction M with
  | nil => exact Nat.le_refl _
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    rw [choices, List.filter_append, List.length_append, count_head, count_head,
      ends, List.length_cons, Nat.pow_succ]
    cases ha : p a <;> cases hb : p b <;>
      simp [ha,hb,Nat.pow_succ,Nat.add_mul,← Nat.mul_assoc] <;> omega

private theorem filter_partition {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => cases h : p x <;> simp [h] <;> omega

private theorem union_count {α : Type} {L : List α} {W : List Nat}
    (p : Nat → α → Bool) {a b : Nat}
    (hc : ∀ C ∈ L, ∃ y ∈ W, p y C = true)
    (hl : ∀ y ∈ W, (L.filter (p y)).length * a ≤ b) :
    L.length * a ≤ W.length * b := by
  induction W generalizing L with
  | nil =>
    have he : L = [] := by
      cases L with
      | nil => rfl
      | cons x L => obtain ⟨_,h,_⟩ := hc x (by simp); contradiction
    simp [he]
  | cons y W ih =>
    let L' := L.filter (fun C => !(p y C))
    have hc' : ∀ C ∈ L', ∃ z ∈ W, p z C = true := by
      intro C hC
      obtain ⟨h,hp⟩ := List.mem_filter.mp hC
      obtain ⟨z,hz,hzc⟩ := hc C h
      rcases List.mem_cons.mp hz with rfl | hz
      · simp [hzc] at hp
      · exact ⟨z,hz,hzc⟩
    have hl' : ∀ z ∈ W, (L'.filter (p z)).length * a ≤ b := by
      intro z hz
      have hs : L'.Sublist L := List.filter_sublist
      exact Nat.le_trans (Nat.mul_le_mul_right a (hs.filter (p z)).length_le)
        (hl z (List.mem_cons_of_mem _ hz))
    rw [← filter_partition L (p y), Nat.add_mul, List.length_cons, Nat.succ_mul,
      Nat.add_comm (W.length * b)]
    exact Nat.add_le_add (hl y List.mem_cons_self) (ih hc' hl')

/-- A row missing at least d matching endpoints covers at most 2⁻ᵈ of
    the transversals. Covering every transversal therefore needs 2^d rows. -/
theorem matching_count {M : History} {W : List Nat} {d : Nat} {R : Nat → Nat → Prop}
    (hnd : (ends M).Nodup) (hc : ∀ C ∈ choices M, ∃ y ∈ W, ∀ x ∈ C, R x y)
    (hl : ∀ y ∈ W, ∀ X : List Nat, X.Nodup → X ⊆ ends M →
      (∀ x ∈ X, R x y) → X.length + d ≤ 2*M.length) :
    2^d ≤ W.length := by
  classical
  let p (y x : Nat) : Bool := decide (R x y)
  have hc' : ∀ C ∈ choices M, ∃ y ∈ W, C.all (p y) = true := by
    intro C hC
    obtain ⟨y,hy,h⟩ := hc C hC
    exact ⟨y,hy,List.all_eq_true.mpr (fun x hx => decide_eq_true (h x hx))⟩
  have hr (y : Nat) (hy : y ∈ W) :
      ((choices M).filter (·.all (p y))).length * 2^d ≤ 2^M.length := by
    let X := (ends M).filter (p y)
    have hs : X.Sublist (ends M) := List.filter_sublist
    have hx := hl y hy X (hnd.sublist hs) hs.subset
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have hb : 2^(X.length + d) ≤ 2^(M.length + M.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add, Nat.pow_add] at hb
    have ht := Nat.le_trans (Nat.mul_le_mul_right (2^d) (count_eligible M (p y))) hb
    rw [Nat.mul_right_comm] at ht
    exact Nat.le_of_mul_le_mul_right ht (Nat.pow_pos (by decide))
  have h := union_count (fun y C => List.all C (p y)) hc' hr
  rw [count_choices, Nat.mul_comm (W.length)] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

end RA

