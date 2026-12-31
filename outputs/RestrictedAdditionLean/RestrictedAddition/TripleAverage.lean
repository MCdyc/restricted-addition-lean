import RestrictedAddition.FullProject

namespace RA.Grouped

/-- Count ordered pairs of distinct exceptional rows in which the second
    row learned the first label indirectly. -/
def indirect (es : History) (R : List Nat) :=
  (R.map (fun i => unseen es (R.erase i) i)).sum

private theorem av_add (R : List Nat) (f g : Nat → Nat) :
    (R.map (fun i => f i + g i)).sum = (R.map f).sum + (R.map g).sum := by
  induction R with
  | nil => simp
  | cons x R ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem av_mul (R : List Nat) (a : Nat) (f : Nat → Nat) :
    (R.map (fun i => a * f i)).sum = a * (R.map f).sum := by
  induction R with
  | nil => simp
  | cons x R ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem av_const (R : List Nat) (a : Nat) :
    (R.map (fun _ => a)).sum = R.length * a := by
  induction R with
  | nil => simp
  | cons x R ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]; omega

private theorem av_le (R : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ R, f i ≤ g i) :
    (R.map f).sum ≤ (R.map g).sum := by
  induction R with
  | nil => simp
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun i hi => h i (by simp [hi])))

private theorem av_erase (R : List Nat) (pos : 0 < R.length) (f : Nat → Nat) :
    (R.map (fun i => ((R.erase i).map f).sum)).sum = (R.length - 1) * (R.map f).sum := by
  have eq : R.map (fun i => f i + ((R.erase i).map f).sum) =
      R.map (fun _ => (R.map f).sum) := by
    apply List.map_congr_left
    intro i hi
    simpa using ((List.perm_cons_erase hi).map f).sum_nat.symm
  have e := congrArg List.sum eq
  rw [av_add,av_const] at e
  have h := Nat.succ_mul (R.length - 1) (R.map f).sum
  rw [show (R.length - 1).succ = R.length by omega] at h
  omega

private theorem av_swap (R S : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => (S.map (f x)).sum)).sum =
    (S.map (fun y => (R.map (fun x => f x y)).sum)).sum := by
  induction R with
  | nil => simp [av_const]
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [av_add]

private theorem av_pair (R : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => ((R.erase x).map (f x)).sum)).sum =
    (R.map (fun y => ((R.erase y).map (fun x => f x y)).sum)).sum := by
  have eq (g : Nat → Nat → Nat) :
      (R.map (fun i => g i i)).sum + (R.map (fun i => ((R.erase i).map (g i)).sum)).sum =
      (R.map (fun i => (R.map (g i)).sum)).sum := by
    rw [← av_add]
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

private theorem unseen_cons (es : History) (R : List Nat) (x i : Nat) :
    unseen es (x::R) i = unseen es [x] i + unseen es R i := by
  rw [unseen_single es (x::R),List.map_cons,List.sum_cons,← unseen_single]

/-- Deleting each row once preserves each ordered pair in all but two lists. -/
private theorem av_indirect (es : History) (R : List Nat) (nd : R.Nodup)
    (big : 3 ≤ R.length) :
    (R.map (fun x => indirect es (R.erase x))).sum = (R.length - 2) * indirect es R := by
  let q := fun i => unseen es (R.erase i) i
  have eq : R.map (fun x => ((R.erase x).map q).sum) =
      R.map (fun x => ((R.erase x).map (unseen es [x])).sum + indirect es (R.erase x)) := by
    apply List.map_congr_left
    intro x hx
    unfold indirect
    rw [← av_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have ne := (nd.mem_erase_iff.mp hi).1
    have mem : x ∈ R.erase i := (List.mem_erase_of_ne ne.symm).mpr hx
    have p := List.perm_cons_erase mem
    rw [List.erase_comm] at p
    rw [← unseen_cons]
    exact (p.filter _).length_eq
  have h := congrArg List.sum eq
  rw [av_erase R (by omega),av_add,av_out] at h
  change (R.length - 1) * indirect es R = _ at h
  have e := Nat.succ_mul (R.length - 2) (indirect es R)
  rw [show (R.length - 2).succ = R.length - 1 by omega] at e
  omega

private theorem av_extra (es : History) (R : List Nat) (c : Nat → Nat) (big : 3 ≤ R.length) :
    (R.map (fun x => ((R.erase x).map (fun i => c i + unseen es [x] i)).sum)).sum =
      (R.length - 1) * (R.map c).sum + indirect es R := by
  simp only [av_add]
  rw [av_erase R (by omega),av_out]

private theorem av_arithmetic {n u v w : Nat} (big : 4 ≤ n)
    (h : n * ((n - 1) * (n - 2)) + (n - 4) * ((n - 2) * u) +
      (n - 2) * ((n - 1) * v + u) ≤ (n - 2) * ((n - 1) * w)) :
    n * (n - 1) + (n - 3) * u + (n - 1) * v ≤ (n - 1) * w := by
  have e : (n - 2) * (n * (n - 1) + (n - 3) * u + (n - 1) * v) =
      n * ((n - 1) * (n - 2)) + (n - 4) * ((n - 2) * u) +
      (n - 2) * ((n - 1) * v + u) := by
    rw [show n - 3 = n - 4 + 1 by omega]
    grind
  rw [← e] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- During induction c i counts contributions from rows already removed. -/
private theorem av_main {R : List Nat} {es : History} {s c : Nat → Nat}
    (nd : R.Nodup) (big : 3 ≤ R.length)
    (all : ∀ A B : List Nat, (A++B).Perm R → B.length = 3 →
      3 + (B.map (fun i => c i + unseen es A i)).sum ≤ (B.map s).sum) :
    R.length * (R.length - 1) + (R.length - 3) * indirect es R +
      (R.length - 1) * (R.map c).sum ≤ (R.length - 1) * (R.map s).sum := by
  induction eqn : R.length using Nat.strongRecOn generalizing R c with
  | ind n ih =>
    by_cases base : R.length = 3
    · have h := all [] R (List.Perm.refl R) base
      simp [unseen] at h
      change 3 + (R.map c).sum ≤ (R.map s).sum at h
      rw [← eqn,base]
      omega
    have long : 4 ≤ R.length := by omega
    have sub (x : Nat) (hx : x ∈ R) :
        (R.length - 1) * (R.length - 2) + (R.length - 4) * indirect es (R.erase x) +
          (R.length - 2) * ((R.erase x).map (fun i => c i + unseen es [x] i)).sum ≤
          (R.length - 2) * ((R.erase x).map s).sum := by
      have len := List.length_erase_of_mem hx
      have step : ∀ A B : List Nat, (A++B).Perm (R.erase x) → B.length = 3 →
          3 + (B.map (fun i => c i + unseen es [x] i + unseen es A i)).sum ≤
          (B.map s).sum := by
        intro A B p sz
        have h := all (x::A) B ((p.cons x).trans (List.perm_cons_erase hx).symm) sz
        simpa only [unseen_cons es A x, Nat.add_assoc] using h
      have h := ih _ (by omega : (R.erase x).length < n)
        (nd.erase x) (by omega) step rfl
      simpa only [len,Nat.sub_sub] using h
    have h := av_le R _ _ sub
    rw [av_add,av_add,av_const,av_mul,av_indirect es R nd big,av_mul,
      av_extra es R c big,av_mul,av_erase R (by omega)] at h
    rw [← eqn]
    exact av_arithmetic long h

theorem triple_average {R : List Nat} {es : History} {s : Nat → Nat}
    (nd : R.Nodup) (big : 3 ≤ R.length)
    (all : ∀ A B : List Nat, (A++B).Perm R → B.length = 3 →
      3 + (B.map (unseen es A)).sum ≤ (B.map s).sum) :
    R.length * (R.length - 1) + (R.length - 3) * indirect es R ≤
      (R.length - 1) * (R.map s).sum := by
  have h := av_main (es:=es) (s:=s) (c:=fun _ => 0) nd big (by
    intro A B p sz
    simpa using all A B p sz)
  simpa [av_const] using h

end RA.Grouped
