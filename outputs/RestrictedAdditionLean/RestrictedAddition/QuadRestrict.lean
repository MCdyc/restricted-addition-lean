import RestrictedAddition.QuadBound

namespace RA.Quad

variable {V L R X : List Nat} {es : History}

theorem inside_induced (hi : inside V es) (X : List Nat) : inside X (Pair.induced es X) := by
  intro e he
  obtain ⟨mem,sel⟩ := List.mem_filter.mp he
  exact ⟨(of_decide_eq_true sel).1,(of_decide_eq_true sel).2,(hi _ mem).2.2⟩

private theorem origin {x y : Nat} (hi : inside X es) (hy : y ∈ X) (p : path x y es) :
    x ∈ X := by
  induction es with
  | nil => exact (show x = y from p).symm ▸ hy
  | cons e s ih =>
    rcases p with p | ⟨rfl,_⟩
    · exact ih (fun z hz => hi z (List.mem_cons_of_mem e hz)) p
    · exact (hi _ List.mem_cons_self).1

/-- Restriction keeps the original partition of the surviving rows.
    A path in the induced history lifts to the full history, so its
    required direct edge survives the same restriction. -/
theorem restrict_rows (nd : V.Nodup) (hi : inside V es) (p : (R++L).Perm V)
    (hc : CleanRows es L) (cl : Gate.Clear es R) (sub : X ⊆ V) (nx : X.Nodup) :
    ∃ T, (R.filter (fun i => decide (i ∈ X)) ++ T).Perm X ∧
      CleanRows (Pair.induced es X) T ∧
      Gate.Clear (Pair.induced es X) (R.filter (fun i => decide (i ∈ X))) := by
  let keep := fun i => decide (i ∈ X)
  have perm : (V.filter keep).Perm X := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) nx).mpr
    intro i
    simp only [List.mem_filter,keep,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have sl : (Pair.induced es X).Sublist es := List.filter_sublist
  refine ⟨L.filter keep,?_,?_,?_⟩
  · rw [← List.filter_append]
    exact (p.filter keep).trans perm
  · intro x y hy ne xy
    obtain ⟨yl,sel⟩ := List.mem_filter.mp hy
    have yx : y ∈ X := of_decide_eq_true sel
    have xx := origin (inside_induced hi X) yx xy
    exact List.mem_filter.mpr ⟨hc x y yl ne (pathMono sl xy),decide_eq_true ⟨xx,yx⟩⟩
  · intro x hx y hy ne xy
    obtain ⟨xr,sx⟩ := List.mem_filter.mp hx
    obtain ⟨yr,sy⟩ := List.mem_filter.mp hy
    exact List.mem_filter.mpr ⟨cl x xr y yr ne (pathMono sl xy),
      decide_eq_true ⟨of_decide_eq_true sx,of_decide_eq_true sy⟩⟩

end RA.Quad
