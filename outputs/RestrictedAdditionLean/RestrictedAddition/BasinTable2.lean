import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono12 {s t : Mask} (inc : le s t) : sub (formula12 s) (formula12 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula12]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap12 : caps false true false .first .first formula12 := by
  unfold caps
  decide +kernel

theorem point12 : pointwise false true false .first .first formula12 := by
  unfold pointwise
  decide +kernel

theorem mono13 {s t : Mask} (inc : le s t) : sub (formula13 s) (formula13 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula13]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap13 : caps false true false .first .middle formula13 := by
  unfold caps
  decide +kernel

theorem point13 : pointwise false true false .first .middle formula13 := by
  unfold pointwise
  decide +kernel

theorem mono14 {s t : Mask} (inc : le s t) : sub (formula14 s) (formula14 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula14]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap14 : caps false true false .first .last formula14 := by
  unfold caps
  decide +kernel

theorem point14 : pointwise false true false .first .last formula14 := by
  unfold pointwise
  decide +kernel

theorem mono15 {s t : Mask} (inc : le s t) : sub (formula15 s) (formula15 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula15]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap15 : caps false true false .middle .first formula15 := by
  unfold caps
  decide +kernel

theorem point15 : pointwise false true false .middle .first formula15 := by
  unfold pointwise
  decide +kernel

theorem mono16 {s t : Mask} (inc : le s t) : sub (formula16 s) (formula16 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula16]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap16 : caps false true false .last .first formula16 := by
  unfold caps
  decide +kernel

theorem point16 : pointwise false true false .last .first formula16 := by
  unfold pointwise
  decide +kernel

theorem mono17 {s t : Mask} (inc : le s t) : sub (formula17 s) (formula17 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula17]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap17 : caps true true false .first .first formula17 := by
  unfold caps
  decide +kernel

theorem point17 : pointwise true true false .first .first formula17 := by
  unfold pointwise
  decide +kernel

end RA.Basin
