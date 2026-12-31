import RestrictedAddition.Direct

namespace RA

private theorem split_slots (S C : List Nat) :
    (S.filter (fun j => j ∈ C)).length + (S.filter (fun j => j ∉ C)).length =
      S.length := by
  induction S with
  | nil => rfl
  | cons j S ih =>
    by_cases h : j ∈ C <;> simp [h] at ih ⊢ <;> omega

/-- The available labels are covered by B without i and the part of S
outside v :: A. Together these account for at most m - 2 slots. -/
theorem slot_count {S A B X : List Nat} {i v m : Nat}
    (hs : S.length ≤ m) (ha : A.Nodup) (hva : v ∉ A) (hsub : v :: A ⊆ S)
    (hb : B.Nodup) (hi : i ∈ B) (heq : A.length = B.length) (hx : X.Nodup)
    (hc : ∀ j ∈ X, (j ∈ B ∧ j ≠ i) ∨ (j ∈ S ∧ j ≠ v ∧ j ∉ A)) :
    X.length < m-1 := by
  have hn : (v :: A).Nodup := List.nodup_cons.mpr ⟨hva, ha⟩
  have hin : v :: A ⊆ S.filter (fun j => j ∈ v :: A) :=
    fun _ hj => List.mem_filter.mpr ⟨hsub hj, decide_eq_true hj⟩
  have hout : X ⊆ B.erase i ++ S.filter (fun j => j ∉ v :: A) := by
    intro j hj
    apply List.mem_append.mpr
    rcases hc j hj with ⟨h, ne⟩ | ⟨h, ne, hna⟩
    · exact .inl (hb.mem_erase_iff.mpr ⟨ne, h⟩)
    · exact .inr (List.mem_filter.mpr ⟨h, by simp [ne, hna]⟩)
  have h₁ := hn.length_le_of_subset hin
  have h₂ := hx.length_le_of_subset hout
  have h₃ := split_slots S (v :: A)
  rw [List.length_cons] at h₁
  rw [List.length_append, List.length_erase_of_mem hi] at h₂
  have h₄ := List.length_pos_of_mem hi
  omega

end RA
