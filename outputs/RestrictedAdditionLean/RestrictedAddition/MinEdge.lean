import RestrictedAddition.MinCount

namespace RA.MinCount
open Pair MissingHunt Grouped

variable {V : List Nat} {es fs : History} {h k : Nat}

/-- Every proper subhistory satisfies the bound at every threshold. -/
def EdgeMinimum (V : List Nat) (es : History) :=
  ∀ fs : History, fs.Sublist es → fs.length < es.length → ∀ k : Nat, 0 < k →
    fs.length ≤ unitBound V.length k + rowOverflow V fs k

/-- Rows which crossed from at least h to below h. -/
def dropped (V : List Nat) (es fs : History) (h : Nat) : List Nat :=
  V.filter (fun i => decide (h ≤ width V es i ∧ width V fs i < h))

theorem mem_dropped {i : Nat} :
    i ∈ dropped V es fs h ↔ i ∈ V ∧ h ≤ width V es i ∧ width V fs i < h := by
  simp [dropped]

theorem dropped_count (sub : fs.Sublist es) (pos : 0 < h) :
    low V fs (h-1) = low V es (h-1) + (dropped V es fs h).length := by
  have go (T : List Nat) :
      (T.filter (fun i => decide (width V fs i ≤ h-1))).length =
        (T.filter (fun i => decide (width V es i ≤ h-1))).length +
        (T.filter (fun i => decide (h ≤ width V es i ∧ width V fs i < h))).length := by
    induction T with
    | nil => simp
    | cons i T ih =>
      have := width_mono sub V i
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
  exact go V

/-- Deleting r edges consumes at most r-1 units of overflow. Any drop
    across the threshold counts separately against the lower-side slope. -/
theorem loss_budget (mini : EdgeMinimum V es) (large : 1 < h) (lt : h ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (sub : fs.Sublist es) (less : fs.length < es.length) :
    rowOverflow V es h - rowOverflow V fs h ≤ es.length - fs.length - 1 ∧
    rowOverflow V es h - rowOverflow V fs h + (dropped V es fs h).length + low V es (h-1) ≤
      es.length - fs.length - 1 + (h-1) := by
  have atH := mini fs sub less h (by omega)
  have before := mini fs sub less (h-1) (by omega)
  have step := threshold_step (B:=V) (es:=fs) (h:=h-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h),dropped_count sub (by omega : 0 < h)] at step
  have := overflow_mono sub V h
  omega

end RA.MinCount
