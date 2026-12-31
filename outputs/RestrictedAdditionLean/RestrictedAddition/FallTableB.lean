import RestrictedAddition.FallLayer

namespace RA.Fall

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_bcd0 : pointwise .bcd false := by
  unfold pointwise
  decide +kernel

theorem point_bcd1 : pointwise .bcd true := by
  unfold pointwise
  decide +kernel

theorem point_bdc0 : pointwise .bdc false := by
  unfold pointwise
  decide +kernel

theorem point_bdc1 : pointwise .bdc true := by
  unfold pointwise
  decide +kernel

end RA.Fall
