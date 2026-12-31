import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono6 {s t : Mask} (inc : le s t) : sub (formula6 s) (formula6 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula6]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap6 : caps true false false .first .middle formula6 := by
  unfold caps
  decide +kernel

theorem point6 : pointwise true false false .first .middle formula6 := by
  unfold pointwise
  decide +kernel

theorem mono7 {s t : Mask} (inc : le s t) : sub (formula7 s) (formula7 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula7]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap7 : caps true false false .first .last formula7 := by
  unfold caps
  decide +kernel

theorem point7 : pointwise true false false .first .last formula7 := by
  unfold pointwise
  decide +kernel

theorem mono8 {s t : Mask} (inc : le s t) : sub (formula8 s) (formula8 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula8]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap8 : caps true false false .middle .first formula8 := by
  unfold caps
  decide +kernel

theorem point8 : pointwise true false false .middle .first formula8 := by
  unfold pointwise
  decide +kernel

theorem mono9 {s t : Mask} (inc : le s t) : sub (formula9 s) (formula9 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula9]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap9 : caps true false false .middle .middle formula9 := by
  unfold caps
  decide +kernel

theorem point9 : pointwise true false false .middle .middle formula9 := by
  unfold pointwise
  decide +kernel

theorem mono10 {s t : Mask} (inc : le s t) : sub (formula10 s) (formula10 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula10]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap10 : caps true false false .last .first formula10 := by
  unfold caps
  decide +kernel

theorem point10 : pointwise true false false .last .first formula10 := by
  unfold pointwise
  decide +kernel

theorem mono11 {s t : Mask} (inc : le s t) : sub (formula11 s) (formula11 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula11]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap11 : caps true false false .last .middle formula11 := by
  unfold caps
  decide +kernel

theorem point11 : pointwise true false false .last .middle formula11 := by
  unfold pointwise
  decide +kernel

end RA.Basin
