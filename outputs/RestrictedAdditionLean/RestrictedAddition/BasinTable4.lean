import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono24 {s t : Mask} (inc : le s t) : sub (formula24 s) (formula24 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula24]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap24 : caps false false true .first .first formula24 := by
  unfold caps
  decide +kernel

theorem point24 : pointwise false false true .first .first formula24 := by
  unfold pointwise
  decide +kernel

theorem mono25 {s t : Mask} (inc : le s t) : sub (formula25 s) (formula25 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula25]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap25 : caps false false true .first .middle formula25 := by
  unfold caps
  decide +kernel

theorem point25 : pointwise false false true .first .middle formula25 := by
  unfold pointwise
  decide +kernel

theorem mono26 {s t : Mask} (inc : le s t) : sub (formula26 s) (formula26 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula26]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap26 : caps false false true .first .last formula26 := by
  unfold caps
  decide +kernel

theorem point26 : pointwise false false true .first .last formula26 := by
  unfold pointwise
  decide +kernel

theorem mono27 {s t : Mask} (inc : le s t) : sub (formula27 s) (formula27 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula27]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap27 : caps false false true .middle .first formula27 := by
  unfold caps
  decide +kernel

theorem point27 : pointwise false false true .middle .first formula27 := by
  unfold pointwise
  decide +kernel

theorem mono28 {s t : Mask} (inc : le s t) : sub (formula28 s) (formula28 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula28]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap28 : caps false false true .middle .middle formula28 := by
  unfold caps
  decide +kernel

theorem point28 : pointwise false false true .middle .middle formula28 := by
  unfold pointwise
  decide +kernel

theorem mono29 {s t : Mask} (inc : le s t) : sub (formula29 s) (formula29 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula29]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap29 : caps false false true .middle .last formula29 := by
  unfold caps
  decide +kernel

theorem point29 : pointwise false false true .middle .last formula29 := by
  unfold pointwise
  decide +kernel

end RA.Basin
