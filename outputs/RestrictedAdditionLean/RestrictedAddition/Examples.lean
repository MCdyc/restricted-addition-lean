import RestrictedAddition.Certificate

namespace RA.Examples

theorem sample₁ : Exact 3 10 (values [1,2,3]) 3 :=
  certified [1,2,3] 10 3 3 3 (by decide +kernel) (by decide +kernel)

theorem sample₂ : Exact 3 5 (values [2,2,2]) 2 :=
  certified [2,2,2] 5 3 2 2 (by decide +kernel) (by decide +kernel)

/-- Eight unsorted entries, including one which starts above K. -/
theorem smallPrefix : Exact 8 8 (values [6,1,4,2,2,5,5,9]) 10 :=
  certified [6,1,4,2,2,5,5,9] 8 8 3 10 (by decide +kernel) (by decide +kernel)

/-- Five ones and four larger entries. The scale criterion is used here. -/
theorem scaled : Exact 9 5 (values [3,1,2,1,5,1,1,4,1]) 16 :=
  certified [3,1,2,1,5,1,1,4,1] 5 9 5 16 (by decide +kernel) (by decide +kernel)

/-- After sorting, the first five entries use the near-full theorem.
The remaining entries can interact with at most one earlier entry. -/
theorem extended : Exact 8 11 (values [1,2,3,4,6,10,10,12]) 10 :=
  certified [1,2,3,4,6,10,10,12] 11 5 4 10 (by decide +kernel) (by decide +kernel)

/-- A legal *optimal* history with positive surplus. The directed cycle
0 → 1 → 2 → 0 duplicates labels before they reach vertex 3. -/
def cycleInput : State := values [1,1,1,4,10,10,10]

def cycleHistory : History :=
  [(0,6),(1,6),(2,6), (0,5),(1,5),(2,5), (0,4),(1,4),(2,4),
   (0,1),(1,2),(2,0), (0,3),(1,3),(2,3)]

theorem cycle_optimum : Exact 7 13 cycleInput 15 :=
  certified [1,1,1,4,10,10,10] 13 4 4 15 (by decide +kernel) (by decide +kernel)

theorem cycle_gap :
    PrefixSize 7 13 cycleInput 4 ∧
    Legal (List.range 7) 13 cycleInput cycleHistory ∧
    cycleHistory.length = greedy 7 13 cycleInput ∧
    surplus 7 4 13 cycleInput cycleHistory = 6 := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold PrefixSize
    decide +kernel
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [cycleHistory,safe]
    decide +kernel
  · decide +kernel
  · decide +kernel

end RA.Examples
