import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono48 {s t : Mask} (inc : le s t) : sub (formula48 s) (formula48 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula48]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap48 : caps true true true .first .last formula48 := by
  unfold caps
  decide +kernel

theorem point48 : pointwise true true true .first .last formula48 := by
  unfold pointwise
  decide +kernel

theorem mono49 {s t : Mask} (inc : le s t) : sub (formula49 s) (formula49 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula49]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap49 : caps true true true .middle .first formula49 := by
  unfold caps
  decide +kernel

theorem point49 : pointwise true true true .middle .first formula49 := by
  unfold pointwise
  decide +kernel

theorem mono50 {s t : Mask} (inc : le s t) : sub (formula50 s) (formula50 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula50]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap50 : caps true true true .middle .middle formula50 := by
  unfold caps
  decide +kernel

theorem point50 : pointwise true true true .middle .middle formula50 := by
  unfold pointwise
  decide +kernel

theorem mono51 {s t : Mask} (inc : le s t) : sub (formula51 s) (formula51 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula51]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap51 : caps true true true .middle .last formula51 := by
  unfold caps
  decide +kernel

theorem point51 : pointwise true true true .middle .last formula51 := by
  unfold pointwise
  decide +kernel

theorem mono52 {s t : Mask} (inc : le s t) : sub (formula52 s) (formula52 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula52]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap52 : caps true true true .last .first formula52 := by
  unfold caps
  decide +kernel

theorem point52 : pointwise true true true .last .first formula52 := by
  unfold pointwise
  decide +kernel

theorem mono53 {s t : Mask} (inc : le s t) : sub (formula53 s) (formula53 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula53]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap53 : caps true true true .last .middle formula53 := by
  unfold caps
  decide +kernel

theorem point53 : pointwise true true true .last .middle formula53 := by
  unfold pointwise
  decide +kernel

end RA.Basin
