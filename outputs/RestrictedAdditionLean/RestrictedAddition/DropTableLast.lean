import RestrictedAddition.DropLayer

namespace RA.Drop

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_101 : pointwise true false true := by
  unfold pointwise
  decide +kernel

theorem point_100 : pointwise true false false := by
  unfold pointwise
  decide +kernel

theorem point_111 : pointwise true true true := by
  unfold pointwise
  decide +kernel

theorem point_110 : pointwise true true false := by
  unfold pointwise
  decide +kernel

end RA.Drop
