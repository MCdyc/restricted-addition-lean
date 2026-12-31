import RestrictedAddition.QuadRestrict
import RestrictedAddition.QuadActual

namespace RA.Quad
open Grouped Gate Pair

variable {n h k m : Nat} {V L R : List Nat} {es : History}

/-- At most four distinguished rows with direct mutual reachabilities. -/
structure ClearFour (V : List Nat) (es : History) (R L : List Nat) : Prop where
  nd : V.Nodup
  hi : inside V es
  hf : fresh es
  p : (R++L).Perm V
  hc : CleanRows es L
  cl : Clear es R
  four : R.length ≤ 4

theorem ClearFour.restrict (w : ClearFour V es R L) {X : List Nat} (sub : X ⊆ V)
    (nx : X.Nodup) :
    ∃ T, ClearFour X (induced es X) (R.filter (fun i => decide (i ∈ X))) T := by
  obtain ⟨T,q,c,z⟩ := restrict_rows w.nd w.hi w.p w.hc w.cl sub nx
  exact ⟨T,nx,inside_induced w.hi X,w.hf.sublist List.filter_sublist,q,c,z,
    Nat.le_trans (List.length_filter_le _ _) w.four⟩

theorem labels (V : List Nat) : V ⊆ List.range (V.sum+1) := by
  intro x hx
  apply List.mem_range.mpr
  induction V with
  | nil => contradiction
  | cons a T ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := ih hm
      omega

theorem ClearFour.size (w : ClearFour V es R L) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    R.length = 4 ∧ 4 ≤ h ∧ h+3 ≤ V.length := by
  have a := (sparse_of_overflow (k:=0) w.nd w.hi w.hf pos w.p w.hc bad).four
  have b := w.four
  have far : h+3 ≤ V.length := Nat.le_of_not_lt fun le =>
    Nat.not_le_of_lt bad (overflow_two w.nd w.hi w.hf pos (by omega))
  refine ⟨by omega,?_,far⟩
  have q := (actual w.nd (labels V) w.hi w.hf pos w.p w.hc w.four bad).length_eq
  apply Nat.le_of_not_lt
  intro sm
  have := overflow_exception_cap w.nd (labels V) w.hi w.hf pos
  have := unitBound_identity (n:=V.length) (m:=h) (by omega)
  have bound := tri_le_tri (a:=h) (b:=3) (by omega)
  rw [show unitBound 3 3 = 3 by decide] at bound
  omega

def Hard (g : History) (V R : List Nat) : Prop :=
  (induced g R).length ≤ 4 ∧
    ∀ L, (R++L).Perm V → CleanRows g L → ¬Transitive g L R

theorem hard_of_loss (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (cl : Clear es R) (four : R.length = 4)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) : Hard es V R := by
  refine ⟨Nat.le_of_not_lt fun five =>
    Nat.not_le_of_lt bad (overflow_five nd hi hf pos p hc cl four five),?_⟩
  exact fun _ q c o => Nat.not_le_of_lt bad (overflow_transitive nd hi hf pos q c cl o)

end RA.Quad
