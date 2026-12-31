import RestrictedAddition.BridgeDefs

namespace RA

/-!
Count one unit of slack at each distinct target in S. The arithmetic argument
does not need freshness once the hypotheses on the incoming lists hold.
-/

private theorem count_with_slack {f : Nat → Nat} {t : Nat} {V S : List Nat}
    (hs : ∀ i ∈ V, f i ≤ t) (hd : S.Nodup) (hsub : S ⊆ V)
    (hlt : ∀ i ∈ S, f i < t) :
    (V.map f).sum + S.length ≤ V.length * t := by
  induction V generalizing S with
  | nil =>
    have h0 := hd.length_le_of_subset hsub
    simpa using h0
  | cons i V ih =>
    have hi := hs i List.mem_cons_self
    have hst : ∀ j ∈ V, f j ≤ t := fun j hj => hs j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases h : i ∈ S
    · have hrest : S.erase i ⊆ V := by
        intro x hx
        obtain ⟨hne,hmem⟩ := hd.mem_erase_iff.mp hx
        exact (List.mem_cons.mp (hsub hmem)).resolve_left hne
      have hind := ih hst (hd.erase i) hrest
        (fun j hj => hlt j (List.mem_of_mem_erase hj))
      have := hlt i h
      rw [List.length_erase_of_mem h] at hind
      omega
    · have hrest : S ⊆ V := by
        intro x hx
        exact (List.mem_cons.mp (hsub hx)).resolve_left (fun eq => h (eq ▸ hx))
      have := ih hst hd hrest hlt
      omega

/-- A witness set of at least m−1 distinct non-full targets contributes
at least m−1 units of slack. -/
theorem uniform_loss {n m : Nat} {es : History} {S : List Nat}
    (_hm : 0 < m) (hi : inside (List.range n) es)
    (hs : ∀ i, i < n → (senders i es).length ≤ m-1)
    (hd : S.Nodup) (hsub : S ⊆ List.range n) (hlen : m-1 ≤ S.length)
    (hlt : ∀ i ∈ S, (senders i es).length < m-1) :
    es.length + (m-1) ≤ n*(m-1) := by
  have h := count_with_slack (f := fun i => (senders i es).length)
    (fun i hi => hs i (List.mem_range.mp hi)) hd hsub hlt
  rw [List.length_range] at h
  rw [count_senders (n := n) (fun e he => List.mem_range.mp (hi e he).2.1)]
  exact Nat.le_trans (Nat.add_le_add_left hlen _) h

private theorem diagonal_step (m : Nat) :
    unitBound (m+1) (m+1) = unitBound m m + m := by
  have hmap : (List.range m).map (fun i => min i (m+1-1)) =
      (List.range m).map (fun i => min i (m-1)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  unfold unitBound
  rw [List.range_succ, List.map_append, List.sum_append, hmap]
  simp

private theorem double_diagonal (m : Nat) :
    unitBound m m + unitBound m m = m*(m-1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [diagonal_step]
    cases m with
    | zero => simp [unitBound]
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ] at ih ⊢
      omega

/-- The full diagonal triangle is exactly the deficit from n(m−1). -/
theorem unitBound_identity {n m : Nat} (hmn : m ≤ n) :
    unitBound n m + unitBound m m = n*(m-1) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m ≤ n
    · have hn : unitBound (n+1) m = unitBound n m + (m-1) := by
        unfold unitBound
        rw [List.range_succ, List.map_append, List.sum_append]
        simp [Nat.min_eq_right (show m-1 ≤ n by omega)]
      rw [hn, Nat.succ_mul]
      specialize ih h
      omega
    · have : n+1 = m := by omega
      rw [this]
      exact double_diagonal m

theorem uniform_loss_bound {n m : Nat} {es : History} {S : List Nat}
    (hm : 0 < m) (hi : inside (List.range n) es)
    (hs : ∀ i, i < n → (senders i es).length ≤ m-1)
    (hd : S.Nodup) (hsub : S ⊆ List.range n) (hlen : m-1 ≤ S.length)
    (hlt : ∀ i ∈ S, (senders i es).length < m-1) (hmn : m ≤ n) :
    es.length ≤ unitBound n m + unitBound (m-1) (m-1) := by
  have h := uniform_loss hm hi hs hd hsub hlen hlt
  have he := unitBound_identity hmn
  have hs' := diagonal_step (m-1)
  rw [Nat.sub_add_cancel hm] at hs'
  omega

end RA
