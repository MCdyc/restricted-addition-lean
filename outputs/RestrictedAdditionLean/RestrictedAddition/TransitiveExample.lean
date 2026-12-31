import RestrictedAddition.ThreeObstruction

namespace RA.TriExample

/-- One strongly connected component with a transitive triangle on 0, 6, 1. -/
def transitive : History :=
  [(5,2),(0,3),(0,5),(0,6),(4,2),(4,5),(1,4),(6,5),
   (1,3),(0,1),(3,6),(0,4),(2,0),(4,3),(6,1)]

theorem transitive_strong :
    ∀ x ∈ List.range 7, ∀ y ∈ List.range 7, SameComponent transitive x y := by
  have e01 : (0,1) ∈ transitive := by decide
  have e14 : (1,4) ∈ transitive := by decide
  have e42 : (4,2) ∈ transitive := by decide
  have e20 : (2,0) ∈ transitive := by decide
  have e05 : (0,5) ∈ transitive := by decide
  have e52 : (5,2) ∈ transitive := by decide
  have e03 : (0,3) ∈ transitive := by decide
  have e36 : (3,6) ∈ transitive := by decide
  have e61 : (6,1) ∈ transitive := by decide
  have center : ∀ x ∈ List.range 7, SameComponent transitive 0 x := by
    intro x hx
    change x ∈ [0,1,2,3,4,5,6] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,.here⟩
    · exact ⟨.prev e01 .here,.prev e14 (.prev e42 (.prev e20 .here))⟩
    · exact ⟨.prev e01 (.prev e14 (.prev e42 .here)),.prev e20 .here⟩
    · exact ⟨.prev e03 .here,.prev e36 (.prev e61 (.prev e14 (.prev e42 (.prev e20 .here))))⟩
    · exact ⟨.prev e01 (.prev e14 .here),.prev e42 (.prev e20 .here)⟩
    · exact ⟨.prev e05 .here,.prev e52 (.prev e20 .here)⟩
    · exact ⟨.prev e03 (.prev e36 .here),.prev e61 (.prev e14 (.prev e42 (.prev e20 .here)))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem transitive_verified :
    inside (List.range 7) transitive ∧ fresh transitive ∧ RowBound 7 4 transitive ∧
    exceptions 7 transitive = [0,1,6] ∧
    (0,6) ∈ transitive ∧ (6,1) ∈ transitive ∧ (0,1) ∈ transitive ∧
    transitive.length = 15 ∧ transitive.length = unitBound 7 4 := by
  have hi : inside (List.range 7) transitive := by unfold inside; decide +kernel
  refine ⟨hi,?_,(checkRows_spec hi).mp ?_,?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

theorem by_transitive : InternalTriple 7 transitive ∧ transitive.length ≤ unitBound 7 4 := by
  obtain ⟨hi,hf,hr,ex,ab,bc,ac,_⟩ := transitive_verified
  refine ⟨⟨List.range 7,List.nodup_range,List.Subset.refl _,transitive_strong,?_⟩,?_⟩
  · decide +kernel
  obtain ⟨L,p,c⟩ := exceptional_split hi
  rw [ex] at p
  have perm : [0,6,1].Perm [0,1,6] := (List.Perm.swap _ _ _).cons _
  exact uniform_transitive (by decide) hi hf hr ((perm.append_right L).trans p) c ab bc ac

end RA.TriExample
