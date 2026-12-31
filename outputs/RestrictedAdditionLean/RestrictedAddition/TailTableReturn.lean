import RestrictedAddition.TailLayer

namespace RA.Tail

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

/- Each branch checks all 16,384 combinations of region and label bits. -/
theorem point_high100 : pointwise (.high) true := by
  unfold pointwise
  decide +kernel

theorem point_high000 : pointwise (.high) false := by
  unfold pointwise
  decide +kernel

theorem point_low100 : pointwise (.low) true := by
  unfold pointwise
  decide +kernel

theorem point_low000 : pointwise (.low) false := by
  unfold pointwise
  decide +kernel

end RA.Tail
