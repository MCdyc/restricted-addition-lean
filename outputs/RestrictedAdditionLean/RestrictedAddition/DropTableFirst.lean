import RestrictedAddition.DropLayer

namespace RA.Drop

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_001 : pointwise false false true := by
  unfold pointwise
  decide +kernel

theorem point_000 : pointwise false false false := by
  unfold pointwise
  decide +kernel

theorem point_011 : pointwise false true true := by
  unfold pointwise
  decide +kernel

theorem point_010 : pointwise false true false := by
  unfold pointwise
  decide +kernel

end RA.Drop
