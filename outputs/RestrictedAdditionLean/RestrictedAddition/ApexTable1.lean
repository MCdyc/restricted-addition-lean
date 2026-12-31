import RestrictedAddition.ApexForms

namespace RA.Apex
open Side
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem point1_bcd : pointwise .bcd true false := by
  unfold pointwise
  decide +kernel

theorem point1_bdc : pointwise .bdc true false := by
  unfold pointwise
  decide +kernel

theorem point1_cbd : pointwise .cbd true false := by
  unfold pointwise
  decide +kernel

theorem point1_cdb : pointwise .cdb true false := by
  unfold pointwise
  decide +kernel

theorem point1_dbc : pointwise .dbc true false := by
  unfold pointwise
  decide +kernel

theorem point1_dcb : pointwise .dcb true false := by
  unfold pointwise
  decide +kernel

theorem points1 (f : Order) : pointwise f true false := by
  cases f
  · exact point1_bcd
  · exact point1_bdc
  · exact point1_cbd
  · exact point1_cdb
  · exact point1_dbc
  · exact point1_dcb

end RA.Apex
