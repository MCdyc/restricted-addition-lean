import RestrictedAddition.Remaining

namespace RA.UniformExamples

/-- Four directed triangles share vertex 0. No other row needs an
indirect label, even though its labels can have multiple paths. -/
def overlapping : History :=
  [(0,8),(1,8),(2,8),(3,8),(0,7),(1,7),(2,7),(3,7),
   (0,6),(1,6),(2,6),(3,6),(0,5),(1,5),(2,5),(3,5),
   (1,3),(1,4),(2,3),(2,4),(1,2),(3,4),(0,1),(0,2),(3,0),(4,0)]

theorem overlapping_verified :
    inside (List.range 9) overlapping ∧ fresh overlapping ∧ RowBound 9 5 overlapping ∧
    exceptions 9 overlapping = [0] ∧ overlapping.length = unitBound 9 5 := by
  have hi : inside (List.range 9) overlapping := by unfold inside; decide +kernel
  refine ⟨hi,?_, (checkRows_spec hi).mp ?_, ?_, ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

/-- A tight history found by reverse search. The two exceptional rows
lie in the same strongly connected component. -/
def dense : History :=
  [(3,2),(5,3),(7,5),(1,8),(4,5),(4,3),(4,8),(1,7),
   (4,6),(0,6),(7,2),(6,3),(0,5),(1,6),(7,4),(1,4),
   (0,3),(0,8),(0,7),(1,2),(8,7),(1,5),(2,4),(8,6),
   (0,2),(0,1)]

theorem dense_verified :
    inside (List.range 9) dense ∧ fresh dense ∧ RowBound 9 5 dense ∧
    exceptions 9 dense = [4,7] ∧ dense.length = unitBound 9 5 ∧
    allowance [4,7] dense = 2 ∧ unitBound 2 2 = 1 := by
  have hi : inside (List.range 9) dense := by unfold inside; decide +kernel
  refine ⟨hi,?_, (checkRows_spec hi).mp ?_, ?_, ?_, ?_, ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

private theorem incompatible {V : List Nat} (b : Blocks dense V)
    (h2 : 2 ∈ V) (h3 : 3 ∈ V) (h4 : 4 ∈ V) (h7 : 7 ∈ V) (h8 : 8 ∈ V) : False := by
  induction b with
  | empty => contradiction
  | @extend R W v old ord loc ih =>
    have back {x y : Nat} (hx : x ∈ R ++ v::W) (e : (x,y) ∈ dense) (hy : y ∈ R) :
        x ∈ R := (List.mem_append.mp hx).resolve_right (fun t => ord x t y hy e)
    have next {x y : Nat} (hy : y ∈ R ++ v::W) (e : (x,y) ∈ dense) (hx : x ∈ v::W) :
        y ∈ v::W := (List.mem_append.mp hy).resolve_left (fun t => ord x hx y t e)
    rcases List.mem_append.mp h4 with a|a
    · have b := back h2 (by decide +kernel) a
      have c := back h3 (by decide +kernel) b
      have d := back h7 (by decide +kernel) b
      have e := back h8 (by decide +kernel) d
      exact ih b c a d e
    · have b := next h3 (by decide +kernel) a
      have c := next h8 (by decide +kernel) a
      have d := next h7 (by decide +kernel) c
      have p : path 3 4 dense := (reaches_spec _ _ _).mp (by decide +kernel)
      have q : path 4 7 dense := (reaches_spec _ _ _).mp (by decide +kernel)
      have f : 4 = v := (List.mem_cons.mp a).resolve_right (fun w =>
        (show (3,4) ∉ dense by decide +kernel) (loc _ _ b w (by decide) p))
      have g : 7 = v := (List.mem_cons.mp d).resolve_right (fun w =>
        (show (4,7) ∉ dense by decide +kernel) (loc _ _ a w (by decide) q))
      omega

/-- The block criterion does not exhaust even histories attaining equality. -/
theorem dense_no_blocks {V : List Nat} (hp : V.Perm (List.range 9)) : ¬ Blocks dense V :=
  fun h => incompatible h (hp.mem_iff.mpr (by decide)) (hp.mem_iff.mpr (by decide))
    (hp.mem_iff.mpr (by decide)) (hp.mem_iff.mpr (by decide)) (hp.mem_iff.mpr (by decide))

end RA.UniformExamples
