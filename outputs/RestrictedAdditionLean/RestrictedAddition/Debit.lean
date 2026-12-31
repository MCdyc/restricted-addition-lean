import RestrictedAddition.TripleGap
import RestrictedAddition.FullProject

namespace RA.Grouped
variable {es : History} {L R A B : List Nat} {t : Nat} {M : Marks}

/-- A vertex pays the difference between the singleton bound and its
actual score. We retain these nonnegative integer charges simultaneously. -/
def debit (es : History) (L R : List Nat) (M : Marks) (i : Nat) :=
  R.length - 1 + takeCount L M i - deg es i

theorem debit_sum (w : Setup es L R t) (m : Allocation es L R t M)
    (sub : B ⊆ R) :
    (B.map (debit es L R M)).sum + (B.map (deg es)).sum =
      B.length * (R.length-1) + (B.map (takeCount L M)).sum := by
  induction B with
  | nil => simp
  | cons i B ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp sub
    have := mark_one w m a
    have := ih b
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    unfold debit at *
    omega

theorem sum_plus (B : List Nat) (f g : Nat → Nat) :
    (B.map (fun i => f i + g i)).sum = (B.map f).sum + (B.map g).sum := by
  induction B with
  | nil => simp
  | cons i B ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- For any group of at most three rows the crossing indirect labels
are paid for in addition to the triangular cost. -/
theorem debit_small (w : Setup es L R t) (m : Allocation es L R t M)
    (sm : 3 ≤ t) (p : (A++B).Perm R) (size : B.length ≤ 3) :
    unitBound B.length B.length + (B.map (unseen es A)).sum ≤
      (B.map (debit es L R M)).sum := by
  have localPay (fs : History) (T : List Nat) (u : Setup fs T B t) :
      (B.map (deg fs)).sum ≤ (T.map (room fs B t)).sum + unitBound B.length B.length := by
    by_cases three : B.length = 3
    · have h := triple_score u three sm
      rw [three,show unitBound 3 3 = 3 by decide]
      exact h
    by_cases emp : B = []
    · simp [emp]
    obtain ⟨_,al⟩ := allocate u
    have h := (allocation_bound u al).1
    have ne : B.length ≠ 0 := fun he => emp (List.length_eq_zero_iff.mp he)
    rcases show B.length = 1 ∨ B.length = 2 by omega with h1 | h2
    · rw [h1] at h ⊢
      rw [show unitBound 1 1 = 0 by decide]
      omega
    · rw [h2] at h ⊢
      rw [show unitBound 2 2 = 1 by decide]
      omega
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := full_project w p
  have h := subscore w m p localPay (f:=fun i => deg es i + unseen es A i)
      ds eq cap ord hc hi
  rw [sum_plus] at h
  have s := debit_sum w m (B:=B) (fun _ hy => p.subset (List.mem_append_right A hy))
  have len := p.length_eq
  rw [List.length_append] at len
  rcases show B.length = 0 ∨ B.length = 1 ∨ B.length = 2 ∨ B.length = 3
    by omega with a | a | a | a <;>
    rw [a] at len s h ⊢ <;>
    simp only [show unitBound 0 0 = 0 by decide,show unitBound 1 1 = 0 by decide,
      show unitBound 2 2 = 1 by decide, show unitBound 3 3 = 3 by decide] at h ⊢ <;>
    omega

end RA.Grouped
