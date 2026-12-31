import RestrictedAddition.TailLayer

namespace RA.Tail

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_dagger110 : pointwise (.dagger true) true := by
  unfold pointwise
  decide +kernel

theorem point_dagger100 : pointwise (.dagger false) true := by
  unfold pointwise
  decide +kernel

theorem point_dagger010 : pointwise (.dagger true) false := by
  unfold pointwise
  decide +kernel

theorem point_dagger000 : pointwise (.dagger false) false := by
  unfold pointwise
  decide +kernel

end RA.Tail
