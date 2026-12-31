import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono18 {s t : Mask} (inc : le s t) : sub (formula18 s) (formula18 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula18]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap18 : caps true true false .first .middle formula18 := by
  unfold caps
  decide +kernel

theorem point18 : pointwise true true false .first .middle formula18 := by
  unfold pointwise
  decide +kernel

theorem mono19 {s t : Mask} (inc : le s t) : sub (formula19 s) (formula19 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula19]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap19 : caps true true false .first .last formula19 := by
  unfold caps
  decide +kernel

theorem point19 : pointwise true true false .first .last formula19 := by
  unfold pointwise
  decide +kernel

theorem mono20 {s t : Mask} (inc : le s t) : sub (formula20 s) (formula20 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula20]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap20 : caps true true false .middle .first formula20 := by
  unfold caps
  decide +kernel

theorem point20 : pointwise true true false .middle .first formula20 := by
  unfold pointwise
  decide +kernel

theorem mono21 {s t : Mask} (inc : le s t) : sub (formula21 s) (formula21 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula21]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap21 : caps true true false .middle .middle formula21 := by
  unfold caps
  decide +kernel

theorem point21 : pointwise true true false .middle .middle formula21 := by
  unfold pointwise
  decide +kernel

theorem mono22 {s t : Mask} (inc : le s t) : sub (formula22 s) (formula22 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula22]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap22 : caps true true false .last .first formula22 := by
  unfold caps
  decide +kernel

theorem point22 : pointwise true true false .last .first formula22 := by
  unfold pointwise
  decide +kernel

theorem mono23 {s t : Mask} (inc : le s t) : sub (formula23 s) (formula23 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula23]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap23 : caps true true false .last .middle formula23 := by
  unfold caps
  decide +kernel

theorem point23 : pointwise true true false .last .middle formula23 := by
  unfold pointwise
  decide +kernel

end RA.Basin
