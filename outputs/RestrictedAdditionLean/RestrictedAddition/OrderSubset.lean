import RestrictedAddition.DirectOrder

namespace RA

/-- A retained entry j remains before i when the original index of j is smaller. -/
private theorem filter_before {L : List Nat} {i j : Nat} {p : Nat → Bool}
    (hd : L.Nodup) (hi : i ∈ L) (hj : j ∈ L)
    (hpj : p j = true) (h : L.idxOf j < L.idxOf i) :
    (L.filter p).idxOf j < (L.filter p).idxOf i := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨ha,hd'⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hi with rfl | hi'
    · simp at h
    have hai : a ≠ i := fun e => ha (e ▸ hi')
    rcases List.mem_cons.mp hj with rfl | hj'
    · simp [hpj,List.idxOf_cons,hai]
    have haj : a ≠ j := fun e => ha (e ▸ hj')
    have lt : L.idxOf j < L.idxOf i := by simpa [List.idxOf_cons,hai,haj] using h
    specialize ih hd' hi' hj' lt
    cases hpa : p a <;> simpa [hpa,List.idxOf_cons,hai,haj] using ih

private theorem index_in_prefix {L : List Nat} {d i : Nat} (h : i ∈ L.take d) :
    L.idxOf i < d := by
  induction L generalizing d with
  | nil => simp at h
  | cons a L ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      rw [List.take_succ_cons] at h
      rcases List.mem_cons.mp h with rfl | h'
      · simp
      rw [List.idxOf_cons]
      have := ih h'
      split <;> omega

/-- Select exactly the first d entries satisfying P, including all earlier
    qualifying entries before each selected vertex. -/
theorem first_few {L : List Nat} {d : Nat} {P : Nat → Prop} (hd : L.Nodup)
    (h : ∃ A : List Nat, A.Nodup ∧ A ⊆ L ∧ d ≤ A.length ∧ ∀ i ∈ A, P i) :
    ∃ B : List Nat, B.Nodup ∧ B ⊆ L ∧ d = B.length ∧
      ∀ i ∈ B, P i ∧ ∀ j ∈ L, P j → L.idxOf j < L.idxOf i → j ∈ B ∧ j ≠ i := by
  classical
  obtain ⟨A,ha,has,hlen,hp⟩ := h
  let p (i : Nat) := decide (P i)
  let Q := L.filter p
  have hs : A ⊆ Q := fun i hi => List.mem_filter.mpr ⟨has hi,decide_eq_true (hp i hi)⟩
  have hl : d ≤ Q.length := Nat.le_trans hlen (ha.length_le_of_subset hs)
  have ht : (Q.take d).Sublist Q := List.take_sublist _ _
  have hf : Q.Sublist L := List.filter_sublist
  have hb := ht.trans hf
  refine ⟨Q.take d,hd.sublist hb,hb.subset,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left hl]
  intro i hi
  obtain ⟨hi',hpi⟩ := List.mem_filter.mp (ht.subset hi)
  refine ⟨of_decide_eq_true hpi,?_⟩
  intro j hj hpj hji
  have lt := filter_before (p := p) hd hi' hj (decide_eq_true hpj) hji
  have hj' : Q.idxOf j < d := Nat.lt_trans lt (index_in_prefix hi)
  have hq : Q.idxOf j < Q.length := Nat.lt_of_lt_of_le hj' hl
  refine ⟨List.mem_take_iff_getElem.mpr ⟨Q.idxOf j,by omega,List.getElem_idxOf hq⟩,?_⟩
  intro eq
  subst j
  exact Nat.lt_irrefl _ hji

end RA

