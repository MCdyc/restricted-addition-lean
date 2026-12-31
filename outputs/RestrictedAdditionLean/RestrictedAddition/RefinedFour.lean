import RestrictedAddition.ActualJoint
import RestrictedAddition.BareLocal
import RestrictedAddition.RootCircuit
import RestrictedAddition.SaturatedGap
import RestrictedAddition.NumberedFour

namespace RA
open Grouped Pair Realize Realize.CoreCut

variable {R L V : List Nat} {es : History} {t δ h : Nat}

def LimitedCore (es : History) (L R : List Nat) (h : Nat) : Prop :=
  (∀ x ∈ R, ∀ y ∈ R, SameComponent (backbone es L R (h-1)) x y) ∧
    ∀ x ∈ R, 1 + ((R.erase x).map (unseen es [x])).sum ≤
      sends es (R.erase x ++ full es L h) x

theorem limited_core (b : Loss V es h) (part : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length) : LimitedCore es L R h := by
  refine ⟨actual_strong b part hc prev,?_⟩
  intro x hx
  have := full_inputs b part hc prev hx
  have := b.2.2.2.2
  omega

theorem double_input (u : LimitedCore es L R h) (hidden : 0 < indirect es R)
    (nd : R.Nodup) :
    ∃ x ∈ R, 2 ≤ sends es (R.erase x ++ full es L h) x := by
  apply Classical.byContradiction
  intro no
  have cl : Gate.Clear es R := by
    intro x hx y hy ne path'
    apply Classical.byContradiction
    intro miss
    have pos : 0 < unseen es [x] y := by
      simp [unseen,(reaches_spec x y es).mpr path',miss]
    have m : y ∈ R.erase x := nd.mem_erase_iff.mpr ⟨ne.symm,hy⟩
    have lim := u.2 x hx
    rw [((List.perm_cons_erase m).map _).sum_nat,List.map_cons,List.sum_cons] at lim
    exact no ⟨x,hx,by omega⟩
  exact Nat.not_lt_of_ge (Nat.le_of_eq (Quad.indirect_clear nd cl)) hidden

/-- Either the actual four-row target is reached, or a four-row loss has
unit excess, no gaps, and a double input at some distinguished vertex. -/
theorem four_refined (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) :
    FourFailure ∨ (es.length = unitBound V.length h + rowOverflow V es h + 1 ∧
      0 < indirect es R ∧ totalFlex es L R (h-1) + indirect es R +
        FourHidden.vacancies V es R h ≤ 3 ∧
      (∃ T, T.Perm L ∧ T.Pairwise (fun x y => (y,x) ∉ es) ∧
        FourHidden.gaps es T R (h-1) = 0) ∧
      (∃ x ∈ R, 2 ≤ sends es (R.erase x ++ full es L h) x) ∧
      2 ≤ (active es L R (h-1)).length ∧ LimitedCore es L R h) := by
  by_cases z : indirect es R = 0
  · exact .inl (four_failure_of_clear b (R:=R) (L:=L)
      ⟨b.1,b.2.1,b.2.2.1,p,hc,Quad.clear_zero z,by omega⟩)
  have lim := limited_core b p hc (by rw [four]; exact SmallerLocal.four)
  have nd := (List.nodup_append.mp (p.symm.nodup b.1)).1
  have eq := (actual_four b p hc four (by omega)).1
  obtain ⟨T,pm,ord,budget⟩ := FourHidden.ordered b p hc four (k:=1) eq.symm
  have sm := FourHidden.min_threshold b p hc four
  exact .inr ⟨eq,by omega,by omega,⟨T,pm,ord,by omega⟩,
    double_input lim (by omega) nd,actual_two b p hc (by omega),lim⟩

theorem compress_single_inputs (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) (one : ∀ x ∈ R, sends es (R.erase x ++ full es L h) x ≤ 1) :
    FourFailure := by
  rcases four_refined b p hc four with yes | ⟨_,_,_,_,⟨x,hx,two⟩,_⟩
  · exact yes
  · have := one x hx
    omega

end RA
