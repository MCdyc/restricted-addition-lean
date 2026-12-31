import RestrictedAddition.TailLayer

namespace RA.Tail

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_bow011 : pointwise (.bow true true) false := by
  unfold pointwise
  decide +kernel

theorem point_bow010 : pointwise (.bow true false) false := by
  unfold pointwise
  decide +kernel

theorem point_bow001 : pointwise (.bow false true) false := by
  unfold pointwise
  decide +kernel

theorem point_bow000 : pointwise (.bow false false) false := by
  unfold pointwise
  decide +kernel

end RA.Tail
