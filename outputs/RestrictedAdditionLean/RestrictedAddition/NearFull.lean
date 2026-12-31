import RestrictedAddition.Clique
import RestrictedAddition.Forward

/-!
Arbitrary inputs with at most one exceptional target.
A clique of already used pairs can be extended to include all but at most
one endpoint per missing pair. The auxiliary history used for counting
is not claimed to satisfy the numerical bound.
-/

namespace RA

/-- At most one deletion for each missing pair, preserving a given clique. -/
theorem extend_clique {V F : List Nat} {es : History} {q : Nat}
    (hn : V.Nodup) (hi : inside V es) (hf : fresh es)
    (ht : unitBound V.length V.length ≤ es.length + q)
    (hF : F ⊆ V) (hfc : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → adj es x y) :
    ∃ W : List Nat, W.Nodup ∧ W ⊆ V ∧ F ⊆ W ∧ V.length ≤ W.length + q ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → adj es x y := by
  induction q generalizing es with
  | zero =>
    exact ⟨V, hn, List.Subset.refl _, hF, Nat.le_refl _, complete_of_length hn hi hf ht⟩
  | succ q ih =>
    by_cases hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj es x y
    · exact ⟨V, hn, List.Subset.refl _, hF, Nat.le_add_right _ _, hc⟩
    simp only [Classical.not_forall] at hc
    obtain ⟨x, hx, y, hy, hxy, hm⟩ := hc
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
      · intro h; exact hm (Or.inl (h.symm ▸ he))
      · intro h
        have eq : (y,x) = e := congrArg Prod.swap h
        exact hm (Or.inr (eq.symm ▸ he))
    have hfc' : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → adj ((x,y) :: es) u v := by
      intro u hu v hv huv
      rcases hfc u hu v hv huv with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    obtain ⟨W, hw, hs, hfw, hlen, hcw⟩ :=
      ih hi' hf' (by rw [List.length_cons]; omega) hfc'
    have hz : ∃ z, (z = x ∨ z = y) ∧ z ∉ F := by
      by_cases h : x ∈ F
      · exact ⟨y, Or.inr rfl, fun h' => hm (hfc x h y h' hxy)⟩
      · exact ⟨x, Or.inl rfl, h⟩
    obtain ⟨z, hzy, hzf⟩ := hz
    refine ⟨W.erase z, hw.erase z, List.erase_subset.trans hs, ?_, ?_, ?_⟩
    · intro i hiF
      have hne : i ≠ z := fun h => hzf (h ▸ hiF)
      exact (List.mem_erase_of_ne hne).mpr (hfw hiF)
    · by_cases h : z ∈ W
      · rw [List.length_erase_of_mem h]; omega
      · rw [List.erase_of_not_mem h]; omega
    · intro u hu v hv huv
      have hh := hcw u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv) huv
      have hu' : u ≠ z := fun h => hw.not_mem_erase (h ▸ hu)
      have hv' : v ≠ z := fun h => hw.not_mem_erase (h ▸ hv)
      rcases hzy with rfl | rfl <;> simpa [adj, hu', hv'] using hh

/-- Without any requirement on the total sum, counting a clique through
the last entry bounds the gain over all pairs of the first n entries. -/
theorem last_target_bound {n K : Nat} {a : State} {es : History}
    (hs : monoOn (n+1) a) (hl : Legal (List.range (n+1)) K a es) :
    es.length ≤ unitBound n n + cap K a n := by
  obtain ⟨hi,hf,hsafe⟩ := hl
  have hp := pair_bound List.nodup_range hi hf
  let q := unitBound (n+1) (n+1) - es.length
  have hl : unitBound (List.range (n+1)).length (List.range (n+1)).length ≤ es.length + q :=
    by rw [List.length_range]; unfold q; omega
  have hF : [n] ⊆ List.range (n+1) := by simp
  obtain ⟨W, hw, hsW, hnW, hlen, hc⟩ :=
    extend_clique List.nodup_range hi hf hl hF (by simp)
  have hn : n ∈ W := hnW (by simp)
  have hcap : W.length ≤ cap K a n + 1 := by
    by_cases h2 : 2 ≤ W.length
    · have hb := subclique_bound hw h2 hsafe hc
      have hlt : ∀ x ∈ W.erase n, x < n := by
        intro x hx
        have hu := List.mem_range.mp (hsW (List.mem_of_mem_erase hx))
        have hne : x ≠ n := fun h => hw.not_mem_erase (h ▸ hx)
        omega
      obtain ⟨hsz,hmin⟩ := prefix_minimum hs (Nat.le_succ n) (hw.erase n) hlt
      have hsum := ((List.perm_cons_erase hn).map a).sum_nat
      simp only [List.map_cons, List.sum_cons] at hsum
      have hfit := le_cap hsz (K := K) (a := a) (by omega)
      rw [List.length_erase_of_mem hn] at hfit
      omega
    · omega
  simp only [List.length_range] at hp hlen
  unfold q at hlen
  rw [diagonal_bound, List.range_succ, List.sum_append, List.sum_singleton] at hp hlen
  rw [diagonal_bound]
  omega

theorem greedy_full {n K : Nat} {a : State} (hp : pref a n ≤ K) :
    greedy n K a = unitBound n n := by
  rw [diagonal_bound]
  have he : (List.range n).map (cap K a) = (List.range n).map id := by
    apply List.map_congr_left
    intro i hi
    have h := pref_mono a (List.mem_range.mp hi : i + 1 ≤ n)
    rw [pref_succ] at h
    exact Nat.le_antisymm (cap_le K a i) (le_cap (Nat.le_refl _) (Nat.le_trans h hp))
  unfold greedy
  rw [he, List.map_id_fun]
  rfl

/-- If every entry fits together, all pairs can be used. -/
theorem full_bound {n K : Nat} {a : State} {es : History}
    (hp : pref a n ≤ K) (hl : Legal (List.range n) K a es) :
    es.length ≤ greedy n K a := by
  rw [greedy_full hp]
  simpa only [List.length_range] using pair_bound List.nodup_range hl.1 hl.2.1

/-- Exact greedy optimality when all entries except the largest fit together. -/
theorem near_full_bound {n K : Nat} {a : State} {es : History}
    (hs : monoOn (n+1) a) (hp : pref a n ≤ K)
    (hl : Legal (List.range (n+1)) K a es) :
    es.length ≤ greedy (n+1) K a := by
  have h := last_target_bound hs hl
  rw [← greedy_full hp] at h
  simpa [greedy, List.range_succ, List.sum_append] using h

end RA
