import RestrictedAddition.PairDefs

namespace RA.Pair

private theorem last_slot (m t : Nat) :
    unitBound (m+1) (t+1) = unitBound m (t+1) + min m t := by
  unfold unitBound
  rw [List.range_succ,List.map_append,List.sum_append]
  simp

/-- Increasing the cap by the prefix length leaves r extra slots in each
subsequent row. -/
theorem shifted {t r : Nat} (n : Nat) :
    unitBound (r+n) (r+t+1) = unitBound r (r+t+1) + n*r + unitBound n (t+1) := by
  induction n with
  | zero => simp [unitBound]
  | succ n ih =>
    rw [show r+n.succ=r+n+1 by omega,last_slot,last_slot n t,Nat.succ_mul,ih]
    omega

/-- Once the prefix reaches the cap, every subsequent row adds t slots. -/
theorem saturated {t r : Nat} (n : Nat) (hr : t ≤ r) :
    unitBound (r+n) (t+1) = unitBound r (t+1) + n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show r+n.succ=r+n+1 by omega,last_slot,Nat.succ_mul,ih]
    omega

end RA.Pair
