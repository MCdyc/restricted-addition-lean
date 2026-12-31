import RestrictedAddition.FallLayer

namespace RA.Fall

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_dbc0 : pointwise .dbc false := by
  unfold pointwise
  decide +kernel

theorem point_dbc1 : pointwise .dbc true := by
  unfold pointwise
  decide +kernel

theorem point_dcb0 : pointwise .dcb false := by
  unfold pointwise
  decide +kernel

theorem point_dcb1 : pointwise .dcb true := by
  unfold pointwise
  decide +kernel

end RA.Fall
