import RestrictedAddition.Overflow

namespace RA

/-- Number of rows whose distinct source count is at most h. -/
def low (B : List Nat) (es : History) (h : Nat) :=
  (B.filter (fun i => decide (width B es i ≤ h))).length

private theorem overflow_step (w : Nat → Nat) (h : Nat) (B : List Nat) :
    (B.map (fun i => w i - h)).sum + (B.filter (fun i => decide (w i ≤ h))).length =
      (B.map (fun i => w i - (h+1))).sum + B.length := by
  induction B with
  | nil => simp
  | cons i B ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,decide_eq_true_eq]
    split
    · rw [List.length_cons]
      omega
    · omega

/-- The change of the objective as h increases by one is low(h) − h. -/
theorem threshold_step {B : List Nat} {es : History} {h : Nat}
    (pos : 0 < h) (lt : h < B.length) :
    unitBound B.length (h+1) + rowOverflow B es (h+1) + h =
      unitBound B.length h + rowOverflow B es h + low B es h := by
  have diag : unitBound (h+1) (h+1) = unitBound h h + h := by
    rw [diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]
  have prev := unitBound_identity (Nat.le_of_lt lt)
  have next := unitBound_identity (show h+1 ≤ B.length from lt)
  rw [Nat.add_sub_cancel] at next
  have mult : B.length * (h-1) + B.length = B.length * h := by
    rw [← Nat.mul_succ,show (h-1).succ = h by omega]
  have ov := overflow_step (width B es) h B
  unfold rowOverflow low
  omega

private theorem first_min (f : Nat → Nat) (n : Nat) (pos : 0 < n) :
    ∃ j, 0 < j ∧ j ≤ n ∧ (∀ i, 0 < i → i ≤ n → f j ≤ f i) ∧
      (∀ i, 0 < i → i < j → f j < f i) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨1,by omega,by omega,?_,by intros; omega⟩
      intro i hi le
      rw [show i=1 by omega]
      exact Nat.le_refl _
    obtain ⟨j,hj,le,best,first⟩ := ih (by omega)
    by_cases improve : f (n+1) < f j
    · have before (i) (hi : 0 < i) (lt : i < n+1) : f (n+1) < f i :=
        Nat.lt_of_lt_of_le improve (best i hi (by omega))
      refine ⟨n+1,pos,Nat.le_refl _,?_,before⟩
      intro i hi bound
      rcases Nat.eq_or_lt_of_le bound with rfl | lt
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (before i hi lt)
    · refine ⟨j,hj,by omega,?_,first⟩
      intro i hi bound
      rcases Nat.eq_or_lt_of_le bound with rfl | lt
      · exact Nat.le_of_not_lt improve
      · exact best i hi (by omega)

private theorem overflow_at_one {B : List Nat} {es : History}
    (nd : B.Nodup) (hi : inside B es) (hf : fresh es) :
    es.length ≤ rowOverflow B es 1 := by
  have h (V : List Nat) (sub : V ⊆ B) :
      (V.map (Grouped.deg es)).sum ≤ (V.map (fun i => width B es i - 1)).sum := by
    induction V with
    | nil => simp
    | cons i V ih =>
      obtain ⟨hv,hs⟩ := List.cons_subset.mp sub
      have := (degree_width nd hi hf hv).1
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (by omega) (ih hs)
  rw [← degree_sum_on nd hi]
  exact h B (List.Subset.refl _)

/-- The first minimizing threshold has a strict decrease on its left
and a nonnegative increase on its right. Neither endpoint can violate. -/
theorem best_threshold {B : List Nat} {es : History} {h : Nat}
    (pos : 0 < h) (lt : h < B.length)
    (bad : unitBound B.length h + rowOverflow B es h < es.length)
    (nd : B.Nodup) (hi : inside B es) (hf : fresh es) :
    ∃ j, 0 < j ∧ j < B.length ∧
      unitBound B.length j + rowOverflow B es j < es.length ∧
      low B es (j-1) + 2 ≤ j ∧ j ≤ low B es j := by
  let f (k : Nat) := unitBound B.length k + rowOverflow B es k
  obtain ⟨j,hj,le,best,first⟩ := first_min f B.length (by omega)
  have violates : f j < es.length := Nat.lt_of_le_of_lt (best h pos (by omega)) bad
  have left : 1 < j := by
    have base : es.length ≤ f 1 := by unfold f; have := overflow_at_one nd hi hf; omega
    by_cases eq : j = 1
    · subst j; omega
    · omega
  have right : j < B.length := by
    have last : es.length ≤ f B.length := by unfold f; have := pair_bound nd hi hf; omega
    by_cases eq : j = B.length
    · subst j; omega
    · omega
  refine ⟨j,hj,right,violates,?_,?_⟩
  · have decrease := first (j-1) (by omega) (by omega)
    have step := threshold_step (es:=es) (B:=B) (h:=j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hj] at step
    unfold f at decrease
    omega
  · have increase := best (j+1) (by omega) right
    have step := threshold_step (es:=es) hj right
    unfold f at increase
    omega

end RA
