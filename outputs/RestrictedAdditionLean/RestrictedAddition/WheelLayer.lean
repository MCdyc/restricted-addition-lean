import RestrictedAddition.WheelDefs

namespace RA.Wheel
open Pair Grouped

def X (P Q U V W R : Pred) : Pred :=
  fun i => Q i ∨ P i ∧ (V i ∨ U i ∧ (W i ∨ R i))
def Y (P _Q U V W _R : Pred) : Pred :=
  fun i => P i ∨ U i ∨ V i ∨ W i
def Z (P _Q U V W R : Pred) : Pred :=
  fun i => (P i ∧ U i) ∨ (U i ∧ V i) ∨ (P i ∧ W i) ∨ (U i ∧ W i) ∨ (V i ∧ W i) ∨ R i

end RA.Wheel
