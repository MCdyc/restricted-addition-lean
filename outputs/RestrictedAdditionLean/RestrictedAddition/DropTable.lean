import RestrictedAddition.DropTableFirst
import RestrictedAddition.DropTableLast

namespace RA.Drop

theorem layer_point (f g z : Bool) (s : Mask) (k : Out) :
    count (parents f g z s k) + newCost (layer f g z (more f g z s k)) k ≤ count (layer f g z s) := by
  have all : pointwise f g z := by
    match f, g, z with
    | false, false, true => exact point_001
    | false, false, false => exact point_000
    | false, true, true => exact point_011
    | false, true, false => exact point_010
    | true, false, true => exact point_101
    | true, false, false => exact point_100
    | true, true, true => exact point_111
    | true, true, false => exact point_110
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Drop
