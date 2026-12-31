import RestrictedAddition.GeneralDebit

namespace RA.Grouped
variable {es : History} {L R A B : List Nat} {t δ : Nat}

private theorem cut_diagonal (a b : Nat) :
    unitBound (a+b) (a+b) = unitBound a a + (b*a + unitBound b b) := by
  rw [diagonal_bound,diagonal_bound,diagonal_bound]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,List.range_succ,List.range_succ,List.sum_append,
      List.sum_append,List.sum_singleton,List.sum_singleton,Nat.succ_mul]
    omega

/-- In a counterexample minimal in the number of distinguished rows, every
    nonempty part A already exceeds its own bound by the whole discrepancy.
    Every indirect label sent across this cut increases the excess required.
    The room is recomputed for A using the original degrees, which allocates
    as many marks as possible to A simultaneously at every ordinary row. -/
theorem subset_lower (w : Setup es L R t) (small : R.length ≤ t+1)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (bad : (L.map (room es R t)).sum + unitBound R.length R.length + δ ≤ (R.map (deg es)).sum)
    (p : (A++B).Perm R) (pos : 0 < A.length) :
    (L.map (room es A t)).sum + unitBound A.length A.length +
      (B.map (unseen es A)).sum + δ ≤ (A.map (deg es)).sum := by
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := full_project w p
  have len := p.length_eq
  rw [List.length_append] at len
  have sl : (Pair.induced es (B++L)).Sublist es := List.filter_sublist
  have nd : (A++(B++L)).Nodup := by
    rw [← List.append_assoc]
    exact (p.append_right L).symm.nodup w.nd
  have cost := pad_score (k:=unitBound B.length B.length) nd hi (List.Pairwise.sublist sl w.hf) hc
    (by omega) ds cap (fun _ _ u => mini u (by omega) (by omega))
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
  have rooms := room_step (A:=A) (B:=B) (F:=[]) w (by simpa using p)
  have eqr : room es (A++B) t = room es R t := by
    funext i
    unfold room sends
    rw [p.length_eq,(p.filter _).length_eq]
  rw [eqr] at rooms
  rw [← (p.map (deg es)).sum_nat,List.map_append,List.sum_append,← len,cut_diagonal] at bad
  omega

end RA.Grouped

