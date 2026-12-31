import RestrictedAddition.Projection

namespace RA

/-- If K fits exactly m copies of d, there are at least m such entries,
and all entries are positive multiples of d, then the greedy plan is optimal. -/
theorem optimal_multiples {n m K d : Nat} {a : State} (hs : monoOn n a)
    (hd : 0 < d) (hpos : 0 < m) (hn : m ≤ n)
    (hlo : m*d ≤ K) (hhi : K < (m+1)*d)
    (hfirst : ∀ i, i < m → a i = d)
    (hdiv : ∀ i, i < n → d ∣ a i) :
    Optimal n K a := by
  have hmin (i : Nat) (hi : i < n) : d ≤ a i := by
    rw [← hfirst 0 hpos]
    exact hs 0 i (Nat.zero_le i) hi
  have pre (j : Nat) (hj : j ≤ m) : pref a j = j*d := by
    induction j with
    | zero => simp [pref]
    | succ j ih =>
      rw [pref_succ, ih (by omega), hfirst j hj, Nat.succ_mul]
  have hm : PrefixSize n K a m := by
    refine ⟨hn, by rw [pre m (Nat.le_refl _)]; exact hlo, ?_⟩
    by_cases e : m = n
    · exact .inl e
    · right
      rw [pref_succ, pre m (Nat.le_refl _)]
      rw [Nat.succ_mul] at hhi
      have := hmin m (by omega)
      omega
  apply optimal_scaled hm hpos hs
  intro i hi
  obtain ⟨k,hk⟩ := hdiv i hi
  have hk' : a i = k*d := by rw [hk, Nat.mul_comm]
  have kp : 0 < k := by
    have := hmin i hi
    by_cases h : k = 0
    · simp [h] at hk'
      omega
    · omega
  have bound : projected m K a i ≤ k := by
    unfold projected extra
    split
    · omega
    · next he =>
      by_cases h : k < m
      · have hfit : pref a (m-k) + a i ≤ K := by
          rw [pre (m-k) (by omega), hk', ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          exact hlo
        have hcap := le_cap (by omega) hfit
        omega
      · omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K bound)
  have t := Nat.mul_lt_mul_of_pos_right hhi kp
  rw [Nat.mul_assoc, Nat.mul_comm d k, ← hk'] at t
  exact t

end RA
