import RestrictedAddition.GeneralProject

namespace RA.Grouped

variable {es : History} {L R A B : List Nat} {t k : Nat} {M : Marks}

/-- A score bound for a clear group survives a projection to that group.
    The number of original edges internal to the group is preserved. -/
theorem debit_clear (w : Setup es L R t) (m : Allocation es L R t M)
    (small : R.length ≤ t+1) (p : (A++B).Perm R) (cl : Gate.Clear es B)
    (pay : ∀ fs T, Setup fs T B t → Gate.Clear fs B →
      (Pair.induced es B).length ≤ (Pair.induced fs B).length →
      (B.map (deg fs)).sum ≤ (T.map (room fs B t)).sum + k) :
    B.length * (B.length-1) + (B.map (unseen es A)).sum ≤
      (B.map (debit es L R M)).sum + k := by
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := full_project w p
  have len := p.length_eq
  rw [List.length_append] at len
  have sl : (Pair.induced es (B++L)).Sublist es := List.filter_sublist
  have nd : (A++(B++L)).Nodup := by
    rw [← List.append_assoc]
    exact (p.append_right L).symm.nodup w.nd
  have keep : Pair.induced (Pair.induced es (B++L)) B = Pair.induced es B := by
    unfold Pair.induced
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_append]
    grind
  have cs : Gate.Clear (Pair.induced es (B++L)) B := by
    intro i hi j hj ne path'
    exact List.mem_filter.mpr ⟨cl i hi j hj ne (pathMono sl path'),
      decide_eq_true ⟨List.mem_append_left _ hi,List.mem_append_left _ hj⟩⟩
  have cost := pad_score_clear (k:=k) nd hi (List.Pairwise.sublist sl w.hf) hc
    (by omega) ds cap cs (by rw [keep]; exact pay)
  have same : L.map (credit (Pair.induced es (B++L)) L B [] A.length t) =
      L.map (credit es L B [] A.length t) := by
    apply List.map_congr_left
    intro i il
    have side : sends (Pair.induced es (B++L)) B i = sends es B i := by
      unfold sends
      congr 1
      apply List.filter_congr
      intro b hb
      simp [Pair.induced,hb,il]
    unfold credit
    rw [side,ord i il]
    rfl
  rw [same] at cost
  rw [← List.map_congr_left eq,sum_plus] at cost
  have coverage := local_cover w m p
  have total := debit_sum w m (B:=B) (fun _ h => p.subset (List.mem_append_right A h))
  by_cases e : B = []
  · simp [e]
  have pos := List.length_pos_iff.mpr e
  have eq' : R.length - 1 = A.length + (B.length - 1) := by omega
  rw [eq',Nat.mul_add] at total
  omega

end RA.Grouped
