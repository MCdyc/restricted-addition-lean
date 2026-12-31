import RestrictedAddition.FallTableB
import RestrictedAddition.FallTableC
import RestrictedAddition.FallTableD

namespace RA.Fall

theorem layer_point (f : Side.Order) (z : Bool) (s : Mask) (k : Out) :
    count (parents f z s k) + newCost (layer f z (more f z s k)) k ≤ count (layer f z s) := by
  have all : pointwise f z := by
    match f, z with
    | .bcd, false => exact point_bcd0
    | .bcd, true => exact point_bcd1
    | .bdc, false => exact point_bdc0
    | .bdc, true => exact point_bdc1
    | .cbd, false => exact point_cbd0
    | .cbd, true => exact point_cbd1
    | .cdb, false => exact point_cdb0
    | .cdb, true => exact point_cdb1
    | .dbc, false => exact point_dbc0
    | .dbc, true => exact point_dbc1
    | .dcb, false => exact point_dcb0
    | .dcb, true => exact point_dcb1
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Fall
