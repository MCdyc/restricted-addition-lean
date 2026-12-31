import RestrictedAddition.PadGap

namespace RA.Realize

private theorem fill_pair {K : List Nat} {es : History} (hi : inside K es)
    (hf : fresh es) {a b : Nat} (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b)
    (miss : ¬ adj es a b) :
    inside K ((a,b)::es) ∧ fresh ((a,b)::es) := by
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ha,hb,ab⟩
    · exact hi e he
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hf⟩
    intro e he
    refine ⟨fun h => miss (.inl (h.symm ▸ he)),?_⟩
    intro h
    have eq : (b,a) = e := congrArg Prod.swap h
    exact miss (.inr (eq.symm ▸ he))

/-- Fill each absent pair once, then remove at most one endpoint of each
added pair when passing back to the original graph. The retained clique
contains the prescribed vertex j. -/
theorem large_clique {K : List Nat} {es : History} (nd : K.Nodup) (hi : inside K es)
    (hf : fresh es) {j : Nat} (hj : j ∈ K) :
    ∃ C : List Nat, C.Nodup ∧ C ⊆ K ∧ j ∈ C ∧
      K.length + es.length ≤ C.length + unitBound K.length K.length ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj es x y := by
  suffices claim : ∀ q : Nat, unitBound K.length K.length ≤ es.length + q →
      ∃ C : List Nat, C.Nodup ∧ C ⊆ K ∧ j ∈ C ∧ K.length ≤ C.length + q ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj es x y by
    have le := pair_bound nd hi hf
    obtain ⟨C,d,s,h,c,e⟩ := claim (unitBound K.length K.length - es.length) (by omega)
    exact ⟨C,d,s,h,by omega,e⟩
  intro q
  induction q generalizing es with
  | zero =>
    intro bound
    exact ⟨K,nd,List.Subset.refl _,hj,Nat.le_refl _,complete_of_length nd hi hf bound⟩
  | succ q ih =>
    intro bound
    by_cases all : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj es x y
    · exact ⟨K,nd,List.Subset.refl _,hj,by omega,all⟩
    simp only [Classical.not_forall] at all
    obtain ⟨a,ha,b,hb,ab,miss⟩ := all
    obtain ⟨hi',hf'⟩ := fill_pair hi hf ha hb ab miss
    obtain ⟨C,d,s,h,c,e⟩ := ih hi' hf' (by rw [List.length_cons]; omega)
    obtain ⟨u,ju,endpoint⟩ : ∃ u, j ≠ u ∧ (u = a ∨ u = b) := by
      by_cases ja : j = a
      · exact ⟨b,ja ▸ ab,.inr rfl⟩
      · exact ⟨a,ja,.inl rfl⟩
    refine ⟨C.erase u,d.erase u,List.erase_subset.trans s,(List.mem_erase_of_ne ju).mpr h,
      by rw [List.length_erase]; split <;> omega,?_⟩
    intro x hx y hy xy
    obtain ⟨xu,hx'⟩ := d.mem_erase_iff.mp hx
    obtain ⟨yu,hy'⟩ := d.mem_erase_iff.mp hy
    have hit := e x hx' y hy' xy
    simp only [adj,List.mem_cons,Prod.mk.injEq] at hit
    unfold adj
    grind

end RA.Realize
