import RestrictedAddition.TailTableDagger
import RestrictedAddition.TailTableBowFirst
import RestrictedAddition.TailTableBowLast
import RestrictedAddition.TailTableReturn

namespace RA.Tail

theorem layer_point (mode : Mode) (f : Bool) (s : Mask) (k : Out) :
    count (parents mode f s k) + newCost (layer mode f (more mode f s k)) k ≤
      count (layer mode f s) := by
  have all : pointwise mode f := by
    match mode, f with
    | .dagger true, true => exact point_dagger110
    | .dagger false, true => exact point_dagger100
    | .dagger true, false => exact point_dagger010
    | .dagger false, false => exact point_dagger000
    | .bow true true, true => exact point_bow111
    | .bow true false, true => exact point_bow110
    | .bow false true, true => exact point_bow101
    | .bow false false, true => exact point_bow100
    | .bow true true, false => exact point_bow011
    | .bow true false, false => exact point_bow010
    | .bow false true, false => exact point_bow001
    | .bow false false, false => exact point_bow000
    | .high, true => exact point_high100
    | .high, false => exact point_high000
    | .low, true => exact point_low100
    | .low, false => exact point_low000
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Tail
