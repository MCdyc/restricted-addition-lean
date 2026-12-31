import RestrictedAddition.TailLayer

namespace RA.Tail

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_bow111 : pointwise (.bow true true) true := by
  unfold pointwise
  decide +kernel

theorem point_bow110 : pointwise (.bow true false) true := by
  unfold pointwise
  decide +kernel

theorem point_bow101 : pointwise (.bow false true) true := by
  unfold pointwise
  decide +kernel

theorem point_bow100 : pointwise (.bow false false) true := by
  unfold pointwise
  decide +kernel

end RA.Tail
