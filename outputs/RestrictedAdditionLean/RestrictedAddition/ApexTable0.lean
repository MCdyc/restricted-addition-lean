import RestrictedAddition.ApexForms

namespace RA.Apex
open Side
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem point0_bcd : pointwise .bcd false false := by
  unfold pointwise
  decide +kernel

theorem point0_bdc : pointwise .bdc false false := by
  unfold pointwise
  decide +kernel

theorem point0_cbd : pointwise .cbd false false := by
  unfold pointwise
  decide +kernel

theorem point0_cdb : pointwise .cdb false false := by
  unfold pointwise
  decide +kernel

theorem point0_dbc : pointwise .dbc false false := by
  unfold pointwise
  decide +kernel

theorem point0_dcb : pointwise .dcb false false := by
  unfold pointwise
  decide +kernel

theorem points0 (f : Order) : pointwise f false false := by
  cases f
  · exact point0_bcd
  · exact point0_bdc
  · exact point0_cbd
  · exact point0_cdb
  · exact point0_dbc
  · exact point0_dcb

end RA.Apex
