import RestrictedAddition.ApexForms

namespace RA.Apex
open Side
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem point2_bcd : pointwise .bcd false true := by
  unfold pointwise
  decide +kernel

theorem point2_bdc : pointwise .bdc false true := by
  unfold pointwise
  decide +kernel

theorem point2_cbd : pointwise .cbd false true := by
  unfold pointwise
  decide +kernel

theorem point2_cdb : pointwise .cdb false true := by
  unfold pointwise
  decide +kernel

theorem point2_dbc : pointwise .dbc false true := by
  unfold pointwise
  decide +kernel

theorem point2_dcb : pointwise .dcb false true := by
  unfold pointwise
  decide +kernel

theorem points2 (f : Order) : pointwise f false true := by
  cases f
  · exact point2_bcd
  · exact point2_bdc
  · exact point2_cbd
  · exact point2_cdb
  · exact point2_dbc
  · exact point2_dcb

end RA.Apex
