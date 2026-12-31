import RestrictedAddition.QuadMatching

namespace RA.Quad
open Grouped Pair

variable {V R L X : List Nat} {es : History} {n h m a b : Nat}

/-- Each admissible insertion between designated rows, at *any* point in
time, increases the overflow by at least two. -/
def Saturated (V : List Nat) (es : History) (R L : List Nat) (h : Nat) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ p q : History, es = p ++ q →
    ClearFour V (p ++ (a,b)::q) R L →
      rowOverflow V es h + 2 ≤ rowOverflow V (p ++ (a,b)::q) h

theorem keep_induced (es : History) (s : R ⊆ X) :
    induced (induced es X) R = induced es R := by
  unfold induced
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases ha : e.1 ∈ R
  · by_cases hb : e.2 ∈ R
    · simp [ha,hb,s ha,s hb]
    · simp [hb]
  · simp [ha]

theorem insert_loss (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (can : ¬Saturated V es R L h) :
    ∃ fs, ClearFour V fs R L ∧ (induced fs R).length = (induced es R).length + 1 ∧
      unitBound V.length h + rowOverflow V fs h < fs.length := by
  apply Classical.byContradiction
  intro none
  apply can
  intro a ha b hb p q eq w
  apply Nat.le_of_not_lt
  intro small
  apply none
  refine ⟨_,w,?_,?_⟩
  · rw [eq]
    simp [induced,List.filter_append,ha,hb,Nat.add_assoc]
  · have len : (p ++ (a,b)::q).length = es.length + 1 := by simp [eq,Nat.add_assoc]
    omega

/-- Add operations and pass to an induced counterexample until all
insertions have high cost. The designated vertices are kept throughout. -/
theorem saturated_witness (w : ClearFour V es R L) (sub : V ⊆ List.range n)
    (pos : 0 < h) (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    ∃ X fs T j, X ⊆ V ∧ R ⊆ X ∧ ZeroCore n X fs R T j ∧ Saturated X fs R T j ∧
      (induced es R).length ≤ (induced fs R).length ∧
      unitBound X.length j + rowOverflow X fs j < fs.length := by
  suffices go : ∀ fuel : Nat, 4 ≤ (induced es R).length + fuel →
      ∃ X fs T j, X ⊆ V ∧ R ⊆ X ∧ ZeroCore n X fs R T j ∧ Saturated X fs R T j ∧
        (induced es R).length ≤ (induced fs R).length ∧
        unitBound X.length j + rowOverflow X fs j < fs.length from go 4 (by omega)
  intro fuel
  induction fuel using Nat.strongRecOn generalizing V es L h with
  | ind fuel ih =>
    intro large
    obtain ⟨X,T,j,sx,keep,c,loss⟩ := zero_witness w sub pos bad
    have save := keep_induced es keep
    by_cases sat : Saturated X (induced es X) R T j
    · exact ⟨X,_,T,j,sx,keep,c,sat,by simp [save],loss⟩
    obtain ⟨ys,ww,more,loss'⟩ := insert_loss loss sat
    have pj : 0 < j := by have := c.large; omega
    have cap := (hard_of_loss ww.nd ww.hi ww.hf pj ww.p ww.hc ww.cl c.four_eq loss').1
    rw [save] at more
    obtain ⟨Y,fs,U,k,sy,ry,core,full,inc,excess⟩ :=
      ih (fuel-1) (by omega) ww (sx.trans sub) pj loss' (by omega)
    exact ⟨Y,fs,U,k,sy.trans sx,ry,core,full,by omega,excess⟩

end RA.Quad
