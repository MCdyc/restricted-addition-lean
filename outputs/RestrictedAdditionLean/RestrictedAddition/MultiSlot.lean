import RestrictedAddition.DirectOrder

namespace RA

private theorem split_cover (S C : List Nat) :
    (S.filter (fun j => j ∈ C)).length + (S.filter (fun j => j ∉ C)).length =
      S.length := by
  induction S with
  | nil => rfl
  | cons j S ih =>
    by_cases h : j ∈ C <;> simp [h] at ih ⊢ <;> omega

/-- Reserve K in R before counting X. The three parts of the resulting
cover of X may overlap, so L and R do not need to be disjoint. -/
theorem multi_slot {S A B X L R K : List Nat} {i v m : Nat}
    (hs : S.length ≤ m) (ha : A.Nodup) (hva : v ∉ A) (hsub : v :: A ⊆ S)
    (hb : B.Nodup) (hi : i ∈ B) (heq : A.length - (R.length-1) = B.length)
    (hx : X.Nodup) (hk : K.Nodup) (hkr : K ⊆ R) (hr : R.Nodup)
    (hke : ∀ z ∈ K, z ∉ X) (hl : ∀ z ∈ X, z ∈ L ∨ z ∈ R)
    (hc : ∀ j ∈ X, j ∈ L → (j ∈ B ∧ j ≠ i) ∨ (j ∈ S ∧ j ≠ v ∧ j ∉ A)) :
    X.length + K.length ≤ m-1 := by
  have hn : (v :: A).Nodup := List.nodup_cons.mpr ⟨hva, ha⟩
  have hin : v :: A ⊆ S.filter (fun j => j ∈ v :: A) :=
    fun _ hj => List.mem_filter.mpr ⟨hsub hj, decide_eq_true hj⟩
  let free := R.filter (fun j => j ∉ K)
  have hd : (K ++ free).Nodup := by
    refine List.nodup_append.mpr ⟨hk, hr.filter _, ?_⟩
    intro x hxk z hz he
    exact (of_decide_eq_true (List.mem_filter.mp hz).2) (he ▸ hxk)
  have hres : K ++ free ⊆ R := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hkr h
    · exact (List.mem_filter.mp h).1
  have hout : X ⊆ (B.erase i ++ S.filter (fun j => j ∉ v :: A)) ++ free := by
    intro j hj
    apply List.mem_append.mpr
    rcases hl j hj with hjl | hjr
    · apply Or.inl
      apply List.mem_append.mpr
      rcases hc j hj hjl with ⟨h, ne⟩ | ⟨h, ne, hna⟩
      · exact .inl (hb.mem_erase_iff.mpr ⟨ne, h⟩)
      · exact .inr (List.mem_filter.mpr ⟨h, by simp [ne, hna]⟩)
    · exact .inr (List.mem_filter.mpr ⟨hjr, decide_eq_true (fun h => hke j h hj)⟩)
  have h₁ := hn.length_le_of_subset hin
  have h₂ := hx.length_le_of_subset hout
  have h₃ := split_cover S (v :: A)
  have h₄ := List.length_pos_of_mem hi
  have h₅ := hd.length_le_of_subset hres
  rw [List.length_append] at h₅
  rw [List.length_cons] at h₁
  simp only [List.length_append, List.length_erase_of_mem hi] at h₂
  omega

end RA
