import RestrictedAddition.TriVia
import RestrictedAddition.AllocationBound

namespace RA.TriExample

/-- Seven rows, cap four. The three exceptional rows form a directed
    triangle. Of the three cycle edges, 2 → 0 is the middle one in time. -/
def cycle : History :=
  [(0,3),(0,5),(0,6),(4,6),(4,2),(4,5),(1,4),(6,5),
   (1,3),(0,1),(0,4),(2,0),(4,3),(1,2),(6,1)]

theorem cycle_verified :
    inside (List.range 7) cycle ∧ fresh cycle ∧ RowBound 7 4 cycle ∧
    exceptions 7 cycle = [0,1,2] ∧
    (0,1) ∈ cycle ∧ (1,2) ∈ cycle ∧ (2,0) ∈ cycle ∧
    cycle.length = 15 ∧ cycle.length = unitBound 7 4 := by
  have hi : inside (List.range 7) cycle := by unfold inside; decide +kernel
  refine ⟨hi,?_,(checkRows_spec hi).mp ?_,?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

/-- The shortcut 0 → 2 is absent, but 0 reaches 2 in increasing time.
    Neither of the two other reverse paths exists. -/
theorem cycle_via : Tri.Via cycle 0 1 2 ∧ ¬path 1 0 cycle ∧ ¬path 2 1 cycle := by
  refine ⟨⟨?_,cycle.take 9,cycle.drop 10,?_,?_⟩,?_,?_⟩
  · decide +kernel
  · rfl
  · decide +kernel
  · rw [← reaches_spec]
    decide +kernel
  · rw [← reaches_spec]
    decide +kernel

/-- All three exceptions survive restricting the history to the same
    strongly connected component. In particular, rows 4 and 6 witness
    the two indirect transmissions into rows 0 and 1. -/
theorem cycle_internal : InternalTriple 7 cycle := by
  let B := [0,1,2,4,6]
  have e01 : (0,1) ∈ cycle := by decide +kernel
  have e12 : (1,2) ∈ cycle := by decide +kernel
  have e20 : (2,0) ∈ cycle := by decide +kernel
  have e04 : (0,4) ∈ cycle := by decide +kernel
  have e42 : (4,2) ∈ cycle := by decide +kernel
  have e06 : (0,6) ∈ cycle := by decide +kernel
  have e61 : (6,1) ∈ cycle := by decide +kernel
  have same : ∀ x ∈ B, SameComponent cycle 0 x := by
    intro x hx
    simp only [B,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,.here⟩
    · exact ⟨.prev e01 .here,.prev e12 (.prev e20 .here)⟩
    · exact ⟨.prev e01 (.prev e12 .here),.prev e20 .here⟩
    · exact ⟨.prev e04 .here,.prev e42 (.prev e20 .here)⟩
    · exact ⟨.prev e06 .here,.prev e61 (.prev e12 (.prev e20 .here))⟩
  refine ⟨B,by decide +kernel,?_,?_,?_⟩
  · intro x hx
    simp [B] at hx
    simp
    omega
  · intro x hx y hy
    obtain ⟨ox,xo⟩ := same x hx
    obtain ⟨oy,yo⟩ := same y hy
    exact ⟨oy.trans xo,ox.trans yo⟩
  · decide +kernel

end RA.TriExample

