import RestrictedAddition.GeneralFlex

namespace RA.Grouped
variable {es : History} {L R : List Nat} {t δ : Nat}

def flexLoad (es : History) (L R : List Nat) (t : Nat) : Nat :=
  (L.map (fun i => if 0 < room es R t i ∧ room es R t i < R.length - sends es R i
    then room es R t i else 0)).sum

def flexChoices (es : History) (L R : List Nat) (t : Nat) : Nat :=
  (L.map (fun i => if 0 < room es R t i ∧ room es R t i < R.length - sends es R i
    then R.length - sends es R i else 0)).sum

theorem flex_choices (es : History) (L R : List Nat) (t : Nat) :
    flexChoices es L R t = flexLoad es L R t + totalFlex es L R t := by
  unfold flexChoices flexLoad totalFlex
  rw [← sum_plus]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  split <;> split <;> omega

private theorem one_complement (es : History) (R : List Nat) (t i : Nat) :
    (R.map (fun x => room es (R.erase x) t i)).sum + room es R t i =
      R.length * room es R t i + flexLoad es [i] R t := by
  have re (x : Nat) (hx : x ∈ R) :
      sends es R i = sends es [x] i + sends es (R.erase x) i := by
    have p : R.Perm ([x] ++ R.erase x) := List.perm_cons_erase hx
    unfold sends
    rw [(p.filter _).length_eq,List.filter_append,List.length_append]
  have le (A : List Nat) : sends es A i ≤ A.length := List.length_filter_le _ _
  unfold flexLoad
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  split
  · rename_i f
    have same : R.map (fun x => room es (R.erase x) t i) =
        R.map (fun _ => room es R t i) := by
      apply List.map_congr_left
      intro x hx
      have h := re x hx
      have len := List.length_erase_of_mem hx
      have := List.length_pos_of_mem hx
      unfold room at f ⊢
      omega
    rw [same,List.map_const',List.sum_replicate_nat]
  · rename_i nf
    have s : (R.map (fun x => room es [x] t i)).sum = room es R t i := by
      have h := singletons_room es [i] R t
      simp only [totalFlex,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
      split at h <;> omega
    have eq : (R.map (fun x => room es (R.erase x) t i + room es [x] t i)) =
        R.map (fun _ => room es R t i) := by
      apply List.map_congr_left
      intro x hx
      have h := re x hx
      have len := List.length_erase_of_mem hx
      have := List.length_pos_of_mem hx
      have a := le [x]
      have b := le (R.erase x)
      have l : [x].length = 1 := rfl
      unfold room at nf ⊢
      omega
    rw [← s,← sum_plus,eq,List.map_const',List.sum_replicate_nat,s,Nat.add_zero]

theorem complement_room (es : History) (L R : List Nat) (t : Nat) :
    (R.map (fun x => (L.map (room es (R.erase x) t)).sum)).sum +
      (L.map (room es R t)).sum =
    R.length * (L.map (room es R t)).sum + flexLoad es L R t := by
  induction L with
  | nil => simp [flexLoad,List.map_const',List.sum_replicate_nat]
  | cons i L ih =>
    have hi := one_complement es R t i
    unfold flexLoad at hi ih ⊢
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hi ⊢
    rw [sum_plus,Nat.mul_add]
    omega

private theorem collect_le {f : Nat → Nat} {k : Nat} (cap : ∀ x ∈ R, f x ≤ k) :
    (R.map f).sum ≤ R.length * k := by
  induction R with
  | nil => simp
  | cons x R ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp cap
    have := ih b
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem flex_load_bound (w : Setup es L R t) (small : R.length ≤ t+1) (big : 2 ≤ R.length)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum) :
    δ + flexLoad es L R t + indirect es R ≤ unitBound R.length R.length := by
  have point (x : Nat) (hx : x ∈ R) :
      (L.map (room es (R.erase x) t)).sum + deg es x + unseen es (R.erase x) x ≤
        (L.map (room es R t)).sum + (R.length-1) := by
    have p : (R.erase x ++ [x]).Perm R :=
      List.perm_append_comm.trans (List.perm_cons_erase hx).symm
    have l := List.length_erase_of_mem hx
    have q := subset_lower w small mini (Nat.le_of_eq eq) p (by omega)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at q
    have d := ((List.perm_cons_erase hx).map (deg es)).sum_nat
    rw [List.map_cons,List.sum_cons] at d
    have cut : unitBound R.length R.length = unitBound (R.erase x).length (R.erase x).length +
        (R.erase x).length := by
      rw [diagonal_bound,diagonal_bound,show R.length = (R.erase x).length+1 by omega,
        List.range_succ,List.sum_append,List.sum_singleton]
    omega
  have lim := collect_le point
  rw [sum_plus,sum_plus,Nat.mul_add,← unitBound_identity (Nat.le_refl R.length)] at lim
  have c := complement_room es L R t
  unfold indirect
  omega

/-- For a flexible ordinary row, count every available choice, used or
    unused. Each hidden label consumes two units of the same budget. -/
theorem flex_choices_bound (w : Setup es L R t) (small : R.length ≤ t+1) (big : 2 ≤ R.length)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum) :
    R.length * δ + flexChoices es L R t + 2 * indirect es R ≤ R.length * (R.length-1) := by
  have u := flex_load_bound w small big mini eq
  have v := flex_bound w small mini eq
  have e := Nat.succ_mul (R.length-1) δ
  rw [show (R.length-1).succ = R.length by omega] at e
  rw [flex_choices,← unitBound_identity (Nat.le_refl R.length)]
  omega

end RA.Grouped

