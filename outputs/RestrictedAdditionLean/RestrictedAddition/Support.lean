import RestrictedAddition.BridgeDefs

/-!
A row reached by several paths from one input is charged for that input
only once. This lower bound on the row's value suffices for the reduction
to bounded sets. Untouched entries above the limit are allowed.
-/

namespace RA

private theorem same_sum {xs ys : List Nat} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem split_sum (a : State) {S : List Nat} {i : Nat} (hi : i ∈ S) :
    (S.map a).sum = a i + ((S.erase i).map a).sum := by
  simpa using same_sum ((List.perm_cons_erase hi).map a)

private theorem unchanged (a : State) (e : Edge) {S : List Nat} (h : e.2 ∉ S) :
    S.map (step a e) = S.map a := by
  apply List.map_congr_left
  intro i hi
  have hn : i ≠ e.2 := fun he => h (he ▸ hi)
  simp [step, hn]

/-- Peel off the first operation. If its target contributes to the end
row, its source is also included, unless it was already present. -/
private theorem support_budget {n K y : Nat} {a : State} {es : History}
    (hin : inside (List.range n) es) (hs : safe K a es) (hy : y < n) :
    ∃ S : List Nat, Covers es y S ∧ S.Nodup ∧ (∀ i ∈ S, i < n) ∧
      (S.length ≤ 1 ∨ (S.map a).sum ≤ K) := by
  induction es generalizing a with
  | nil =>
    refine ⟨[y], ?_, by simp, ?_, .inl (by simp)⟩
    · intro x hx
      simp [path] at hx
      simp [hx]
    · simpa using hy
  | cons e es ih =>
    obtain ⟨hfirst, ht⟩ := hs
    have hit : inside (List.range n) es :=
      fun u hu => hin u (List.mem_cons_of_mem _ hu)
    obtain ⟨S, hc, hd, hv, hb⟩ := ih hit ht
    by_cases h2 : e.2 ∈ S
    · have hsum : (S.map (step a e)).sum ≤ K := by
        rcases hb with hlen | hb
        · rw [split_sum (step a e) h2]
          have hz : S.erase e.2 = [] := by
            apply List.length_eq_zero_iff.mp
            rw [List.length_erase_of_mem h2]
            omega
          simpa [hz, step] using hfirst
        · exact hb
      have hcost : a e.1 + (S.map a).sum ≤ K := by
        rw [split_sum (step a e) h2, unchanged a e hd.not_mem_erase] at hsum
        have heq : step a e e.2 = a e.1 + a e.2 := by simp [step]
        rw [heq] at hsum
        rw [split_sum a h2]
        omega
      by_cases h1 : e.1 ∈ S
      · refine ⟨S, ?_, hd, hv, .inr (by omega)⟩
        intro x hx
        rcases hx with hp | ⟨he, _⟩
        · exact hc x hp
        · exact he ▸ h1
      · refine ⟨e.1 :: S, ?_, List.nodup_cons.mpr ⟨h1,hd⟩, ?_, .inr ?_⟩
        · intro x hx
          rcases hx with hp | ⟨he, _⟩
          · exact List.mem_cons_of_mem _ (hc x hp)
          · exact List.mem_cons.mpr (.inl he)
        · intro i hi
          rcases List.mem_cons.mp hi with he | hi
          · subst i
            exact List.mem_range.mp (hin e (by simp)).1
          · exact hv i hi
        · simpa using hcost
    · rw [unchanged a e h2] at hb
      refine ⟨S, ?_, hd, hv, hb⟩
      intro x hx
      rcases hx with hp | ⟨_,hp⟩
      · exact hc x hp
      · exact (h2 (hc e.2 hp)).elim

/-- Every final row has a cover of size at most m. If it contains i, its
size leaves room for all the auxiliary labels attached to i. -/
theorem original_support {n m K : Nat} {a : State} {es : History}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es) {y : Nat} (hy : y < n) :
    ∃ S : List Nat, Covers es y S ∧ S.length ≤ m ∧
      ∀ i ∈ S, S.length + extra m K a i ≤ m := by
  obtain ⟨S, hc, hd, hv, hb⟩ := support_budget hl.1 hl.2.2 hy
  have hlen : S.length ≤ m := by
    obtain ⟨hle, hmin⟩ := prefix_minimum hs (Nat.le_refl n) hd hv
    rcases hb with hshort | hcost
    · omega
    rcases hm.2.2 with heq | hnext
    · omega
    by_cases hlarger : m + 1 ≤ S.length
    · have := pref_mono a hlarger
      omega
    · omega
  refine ⟨S, hc, hlen, ?_⟩
  intro i hi
  unfold extra
  split
  · omega
  · next h =>
      rcases hb with hshort | hcost
      · omega
      rw [split_sum a hi] at hcost
      obtain ⟨_, hmin⟩ := prefix_minimum hs (Nat.le_refl n) (hd.erase i)
        (fun j hj => hv j (List.mem_of_mem_erase hj))
      rw [List.length_erase_of_mem hi] at hmin
      have hcap : S.length - 1 ≤ cap K a i := le_cap (by omega) (by omega)
      omega

end RA

