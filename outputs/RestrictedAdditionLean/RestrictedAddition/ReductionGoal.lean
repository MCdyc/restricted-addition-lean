import RestrictedAddition.LocalMinimum
import RestrictedAddition.ShortHigh
import RestrictedAddition.DeleteHigh
import RestrictedAddition.TimeNormal
import RestrictedAddition.HiddenSync
import RestrictedAddition.LocalDelete

namespace RA
open Grouped Pair

variable {V R L : List Nat} {es : History} {n h : Nat}

/-- A loss already normalized further than the requested four-row target. -/
def FourFailure : Prop :=
  ∃ n V g R L k, Quad.ZeroCore n V g R L k ∧ Quad.Saturated V g R L k ∧
    (induced g R).length ≤ 3 ∧ unitBound V.length k + rowOverflow V g k < g.length

def ReduceToFour : Prop := ∀ V es h, Loss V es h → FourFailure

theorem four_failure_exact (z : FourFailure) :
    ∃ n V g h, Loss V g h ∧ V ⊆ List.range n ∧ (exceptions n g).length = 4 ∧
      indirect g (exceptions n g) = 0 ∧ (induced g (exceptions n g)).length ≤ 3 := by
  obtain ⟨m,X,g,B,T,k,c,_,few,bad⟩ := z
  have := c.large
  refine ⟨m,X,g,k,⟨c.nd,c.hi,c.hf,by omega,bad⟩,c.sub,c.exc.length_eq.trans c.four_eq,c.zero,?_⟩
  rwa [Quad.induced_perm g c.exc]

theorem four_failure_of_clear (u : Loss V es h) (w : Quad.ClearFour V es R L) :
    FourFailure := by
  obtain ⟨X,fs,T,j,_,_,c,sat,_,loss⟩ :=
    Quad.saturated_witness w (Quad.labels V) u.2.2.2.1 u.2.2.2.2
  have := c.large
  exact ⟨_,X,fs,R,T,j,c,sat,Quad.sparse_of_loss c.toClearFour (by omega) loss,loss⟩

theorem four_failure_of_exact (u : Loss V es h) (sub : V ⊆ List.range n)
    (four : (exceptions n es).length = 4) (z : indirect es (exceptions n es) = 0) :
    FourFailure := by
  obtain ⟨T,p,hc⟩ := split_exceptions u.1 sub u.2.1
  exact four_failure_of_clear u (R:=exceptions n es) (L:=T)
    ⟨u.1,u.2.1,u.2.2.1,p,hc,Quad.clear_zero z,by omega⟩

theorem no_four_iff : ¬FourFailure ↔ Quad.ZeroStatement := by
  rw [Quad.zero_iff_saturated]
  constructor
  · intro no m X g B T k c few sat
    exact Nat.le_of_not_lt fun bad => no ⟨m,X,g,B,T,k,c,sat,few,bad⟩
  · rintro z ⟨m,X,g,B,T,k,c,sat,few,bad⟩
    exact Nat.not_lt_of_ge (z m X g B T k c few sat) bad

theorem uniform_iff_reduction : UniformSet ↔ ReduceToFour ∧ Quad.ZeroStatement := by
  constructor
  · intro u
    have no : ∀ {X g k}, ¬Loss X g k := fun ⟨nd,hi,hf,pos,bad⟩ =>
      Nat.not_lt_of_ge (overflow_of_uniform u nd hi hf pos) bad
    exact ⟨fun _ _ _ loss => (no loss).elim,fun _ _ _ _ _ w pos =>
      overflow_of_uniform u w.nd w.hi w.hf pos⟩
  · rintro ⟨r,z⟩
    apply uniform_iff_no_short.mpr
    intro m X g k c
    exact (no_four_iff.mpr z) (r X g k c.loss)

theorem positive_of_reduction (r : ReduceToFour) (z : Quad.ZeroStatement) :
    PositiveGreedy := positive_of_uniform (uniform_iff_reduction.mpr ⟨r,z⟩)

end RA
