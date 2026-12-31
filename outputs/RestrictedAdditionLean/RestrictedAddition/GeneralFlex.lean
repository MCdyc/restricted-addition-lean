import RestrictedAddition.GeneralSubset
import RestrictedAddition.TripleAverage

namespace RA.Grouped
variable {es : History} {L R : List Nat} {t δ : Nat}

/-- Number of unused but individually available marks, summed over
    ordinary rows that can receive a positive number of marks. -/
def totalFlex (es : History) (L R : List Nat) (t : Nat) : Nat :=
  (L.map (fun i => if 0 < room es R t i then R.length - sends es R i - room es R t i else 0)).sum

private theorem av_swap (R S : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => (S.map (f x)).sum)).sum =
    (S.map (fun y => (R.map (fun x => f x y)).sum)).sum := by
  induction R with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_plus]

private theorem av_pair (R : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => ((R.erase x).map (f x)).sum)).sum =
    (R.map (fun y => ((R.erase y).map (fun x => f x y)).sum)).sum := by
  have eq (g : Nat → Nat → Nat) :
      (R.map (fun i => g i i)).sum + (R.map (fun i => ((R.erase i).map (g i)).sum)).sum =
      (R.map (fun i => (R.map (g i)).sum)).sum := by
    rw [← sum_plus]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simpa using ((List.perm_cons_erase hi).map (g i)).sum_nat.symm
  have h := eq f
  rw [av_swap,← eq (fun x y => f y x)] at h
  exact Nat.add_left_cancel h

private theorem unseen_single (es : History) (R : List Nat) (i : Nat) :
    unseen es R i = (R.map (fun x => unseen es [x] i)).sum := by
  induction R with
  | nil => simp [unseen]
  | cons x R ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [unseen,List.filter_cons,List.filter_nil]
    split <;> simp [Nat.add_comm]

private theorem av_out (es : History) (R : List Nat) :
    (R.map (fun x => ((R.erase x).map (unseen es [x])).sum)).sum = indirect es R := by
  rw [av_pair R (fun x y => unseen es [x] y)]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun i _ => (unseen_single es (R.erase i) i).symm


private theorem collect_singletons (es : History) (R : List Nat) (t i : Nat) :
    (R.map (fun x => room es [x] t i)).sum =
      room es R t i + (if 0 < room es R t i then R.length - sends es R i - room es R t i else 0) := by
  by_cases pos : 0 < t - deg es i
  · have e : (R.map (fun x => room es [x] t i)).sum + sends es R i = R.length := by
      induction R with
      | nil => simp [sends]
      | cons x R ih =>
        by_cases xi : (x,i) ∈ es <;> simp [room,sends,xi] at ih ⊢ <;> omega
    unfold room at e ⊢
    split <;> omega
  · have e (x : Nat) : room es [x] t i = 0 := by unfold room; omega
    simp only [e,List.map_const',List.sum_replicate_nat]
    unfold room
    split <;> omega

theorem singletons_room (es : History) (L R : List Nat) (t : Nat) :
    (R.map (fun x => (L.map (room es [x] t)).sum)).sum =
      (L.map (room es R t)).sum + totalFlex es L R t := by
  rw [av_swap R L (fun x => room es [x] t)]
  simp only [collect_singletons,sum_plus,totalFlex]

private theorem av_le (R : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ R, f i ≤ g i) :
    (R.map f).sum ≤ (R.map g).sum := by
  induction R with
  | nil => simp
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun i hi => h i (by simp [hi])))

/-- Each singleton can demand all of its available marks in a separate
    projection. The sum of these demands charges flexibility as well
    as indirect labels. -/
theorem flex_total (w : Setup es L R t) (small : R.length ≤ t+1)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (bad : (L.map (room es R t)).sum + unitBound R.length R.length + δ ≤ (R.map (deg es)).sum) :
    (L.map (room es R t)).sum + totalFlex es L R t + indirect es R + R.length*δ ≤
      (R.map (deg es)).sum := by
  have all := av_le R (fun x => (L.map (room es [x] t)).sum +
      ((R.erase x).map (unseen es [x])).sum + δ) (deg es) (by
    intro x hx
    have p : ([x]++R.erase x).Perm R := (List.perm_cons_erase hx).symm
    have h := subset_lower w small mini bad p (by simp)
    simpa [show unitBound 1 1 = 0 by decide] using h)
  rw [sum_plus,sum_plus,singletons_room,av_out,List.map_const',List.sum_replicate_nat] at all
  exact all

theorem flex_bound (w : Setup es L R t) (small : R.length ≤ t+1)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum) :
    (R.length-1)*δ + totalFlex es L R t + indirect es R ≤ unitBound R.length R.length := by
  by_cases e : R = []
  · simp [e,totalFlex,room,indirect,List.map_const',List.sum_replicate_nat]
  have p := List.length_pos_iff.mpr e
  have all := flex_total w small mini (Nat.le_of_eq eq)
  have h := Nat.succ_mul (R.length-1) δ
  rw [show (R.length-1).succ = R.length by omega] at h
  omega

end RA.Grouped

