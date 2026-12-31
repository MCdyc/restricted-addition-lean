import RestrictedAddition.QuadBound

namespace RA.Quad

/-- Deleting one vertex and lowering the threshold keeps n-h fixed.
This identity gives the exact correction to the aggregate bound. -/
private theorem correction {n h : Nat} (large : 4 ≤ h) (far : h+3 ≤ n) :
    (n-2)*unitBound n h = n * unitBound (n-1) (h-1) + (n-h)*(n-h+1) := by
  have step := bound_step (n-1) (h-2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 2 ≤ h),
    show h - 2 + 1 = h - 1 by omega] at step
  have total := unitBound_identity (n:=n) (m:=h) (by omega)
  have diag := unitBound_identity (Nat.le_refl h)
  have e₁ : n = (n-2)+2 := by omega
  have e₂ : n-1 = (n-2)+1 := by omega
  have e₃ : n = h+(n-h) := by omega
  have e₄ : h = (h-1)+1 := by omega
  grind

theorem average {n h p E O r : Nat} (large : 4 ≤ h) (far : h+3 ≤ n)
    (size : p ≤ n-h+1+r) (bad : unitBound n h + O < E)
    (agg : (n-2)*E ≤ n * unitBound (n-1) (h-1) + ((n-2)*O + (n-h)*p)) :
    (n-2)*(E - (unitBound n h + O)) ≤ (n-h)*r := by
  have bound := Nat.mul_le_mul_left (n-h) size
  rw [Nat.mul_add] at bound
  have split := congrArg (fun z => (n-2)*z) (Nat.sub_add_cancel (Nat.le_of_lt bad))
  simp only [Nat.mul_add] at split
  have step := correction large far
  omega

end RA.Quad
