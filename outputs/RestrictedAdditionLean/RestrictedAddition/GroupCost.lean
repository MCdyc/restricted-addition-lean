import RestrictedAddition.GroupDefs

namespace RA.Grouped

private theorem full_fit (es : History) (L B F : List Nat) (s : Nat) :
    Fits es L B F s (s + F.length) := by
  have room (i : Nat) : s + sends es F i ≤ s + F.length :=
    Nat.add_le_add_left (List.length_filter_le _ _) _
  exact ⟨fun v _ => room v,fun i _ _ => room i⟩

private theorem diagonal_succ (k : Nat) :
    unitBound (k+1) (k+1) = unitBound k k + k := by
  unfold unitBound
  rw [List.range_succ,List.map_append,List.sum_append]
  have prefixEq : (List.range k).map (fun i => min i (k+1-1)) =
      (List.range k).map (fun i => min i (k-1)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  rw [prefixEq]
  simp

private theorem plan_aux (es : History) (L R : List Nat) (s : Nat) :
    ∃ w, Plan es L s R w ∧ w + R.length / 2 =
      unitBound R.length R.length + unitBound R.length R.length + R.length*s := by
  match R with
  | [] => exact ⟨0,.nil s,by simp [unitBound]⟩
  | [a] =>
    refine ⟨_,Plan.step (B:=[a]) (F:=[]) (.inl rfl) (full_fit es L [a] [] s)
      (.nil _),?_⟩
    simp [unitBound]
  | a::b::F =>
    obtain ⟨w,rest,cost⟩ := plan_aux es L F (s+2)
    refine ⟨_,Plan.step (B:=[a,b]) (F:=F) (.inr rfl) (full_fit es L [a,b] F s) rest,?_⟩
    have two : unitBound 2 2 = 1 := by decide
    simp only [List.length_cons,List.length_nil,two] at *
    rw [diagonal_succ (F.length+1),diagonal_succ F.length]
    rw [Nat.mul_add] at cost
    simp only [Nat.succ_mul]
    omega
termination_by R.length
decreasing_by simp; omega

/-- Pair consecutive exceptional vertices and charge each group for
all potential outside senders. Each complete pair saves one slot. -/
theorem plan_cost (es : History) (L R : List Nat) :
    ∃ w, Plan es L 0 R w ∧ w + R.length / 2 =
      unitBound R.length R.length + unitBound R.length R.length := by
  simpa using plan_aux es L R 0

end RA.Grouped
