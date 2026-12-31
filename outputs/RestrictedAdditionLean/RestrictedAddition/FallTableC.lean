import RestrictedAddition.FallLayer

namespace RA.Fall

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_cbd0 : pointwise .cbd false := by
  unfold pointwise
  decide +kernel

theorem point_cbd1 : pointwise .cbd true := by
  unfold pointwise
  decide +kernel

theorem point_cdb0 : pointwise .cdb false := by
  unfold pointwise
  decide +kernel

theorem point_cdb1 : pointwise .cdb true := by
  unfold pointwise
  decide +kernel

end RA.Fall
