import RestrictedAddition.GeneralTwin

namespace RA.Grouped

variable {es : History} {L R A B : List Nat} {t δ : Nat}

/-- Extra marks that can be claimed when the two parts are allowed
    to choose independently. -/
def overlap (es : History) (A B : List Nat) (t i : Nat) :=
  room es A t i + room es B t i - room es (A++B) t i

private theorem cut_diagonal (a b : Nat) :
    unitBound (a+b) (a+b) = unitBound a a + (b*a + unitBound b b) := by
  rw [diagonal_bound,diagonal_bound,diagonal_bound]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,List.range_succ,List.range_succ,List.sum_append,
      List.sum_append,List.sum_singleton,List.sum_singleton,Nat.succ_mul]
    omega

theorem overlap_eq (es : History) (A B : List Nat) (t i : Nat) :
    overlap es A B t i = min (min (A.length - sends es A i) (B.length - sends es B i))
      (min (room es (A++B) t i)
        ((A++B).length - sends es (A++B) i - room es (A++B) t i)) := by
  have e : sends es (A++B) i = sends es A i + sends es B i := by
    simp [sends,List.filter_append]
  have ha : sends es A i ≤ A.length := List.length_filter_le _ _
  have hb : sends es B i ≤ B.length := List.length_filter_le _ _
  unfold overlap room
  rw [e,List.length_append]
  omega

private theorem overlap_sum (es : History) (A B L : List Nat) (t : Nat) :
    (L.map (overlap es A B t)).sum + (L.map (room es (A++B) t)).sum =
      (L.map (room es A t)).sum + (L.map (room es B t)).sum := by
  rw [← sum_plus,← sum_plus]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have e : sends es (A++B) i = sends es A i + sends es B i := by
    simp [sends,List.filter_append]
  unfold overlap room
  rw [e,List.length_append]
  omega

/-- The hidden labels crossing any nontrivial cut in either direction
    and the extra marks available on that cut consume the same budget. -/
theorem split_bound (w : Setup es L R t) (small : R.length ≤ t+1)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum)
    (p : (A++B).Perm R) (pa : 0 < A.length) (pb : 0 < B.length) :
    δ + (B.map (unseen es A)).sum + (A.map (unseen es B)).sum +
      (L.map (overlap es A B t)).sum ≤ A.length * B.length := by
  have a := subset_lower w small mini (Nat.le_of_eq eq) p pa
  have b := subset_lower w small mini (Nat.le_of_eq eq)
    (List.perm_append_comm.trans p) pb
  have e : room es (A++B) t = room es R t := by
    funext i
    unfold room sends
    rw [p.length_eq,(p.filter _).length_eq]
  have sums := overlap_sum es A B L t
  rw [e] at sums
  rw [← (p.map (deg es)).sum_nat,List.map_append,List.sum_append,← p.length_eq,
    List.length_append,cut_diagonal,Nat.mul_comm B.length] at eq
  omega

/-- Count ordinary rows where x is among the choices on a flexible row. -/
def flexAt (es : History) (L R : List Nat) (t x : Nat) : Nat :=
  (L.filter (fun i => decide ((x,i) ∉ es ∧ 0 < room es R t i ∧
    room es R t i < R.length - sends es R i))).length

private theorem singleton_overlap (es : History) (L R : List Nat) (t x : Nat) (hx : x ∈ R) :
    (L.map (overlap es [x] (R.erase x) t)).sum = flexAt es L R t x := by
  have p : ([x] ++ R.erase x).Perm R := (List.perm_cons_erase hx).symm
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih,overlap_eq]
    have same : sends es ([x]++R.erase x) i = sends es R i := (p.filter _).length_eq
    have sum : sends es R i = sends es [x] i + sends es (R.erase x) i := by
      rw [← same]
      simp only [sends,List.filter_append,List.length_append]
    have len : [x].length + (R.erase x).length = R.length := by
      rw [← List.length_append,p.length_eq]
    clear ih
    simp only [flexAt,room,same,p.length_eq,List.filter_cons]
    by_cases xi : (x,i) ∈ es
    · have a : sends es [x] i = 1 := by simp [sends,xi]
      rw [a]
      simp [xi]
    · have a : sends es [x] i = 0 := by simp [sends,xi]
      rw [a] at sum ⊢
      split <;> rename_i h <;> simp [xi] at h <;> simp only [List.length_cons,List.length_nil] at len ⊢ <;> omega

/-- In particular, each exceptional row separately has at most r-1
    positions for all incoming and outgoing indirect labels, available
    flexible marks and the global discrepancy combined. -/
theorem point_bound (w : Setup es L R t) (small : R.length ≤ t+1) (big : 2 ≤ R.length)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum)
    {x : Nat} (hx : x ∈ R) :
    δ + ((R.erase x).map (unseen es [x])).sum + unseen es (R.erase x) x +
      flexAt es L R t x ≤ R.length - 1 := by
  have p : ([x] ++ R.erase x).Perm R := (List.perm_cons_erase hx).symm
  have h := split_bound w small mini eq p (by simp) (by rw [List.length_erase_of_mem hx]; omega)
  rw [singleton_overlap es L R t x hx] at h
  simpa [List.length_erase_of_mem hx] using h

end RA.Grouped

