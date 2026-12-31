import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono42 {s t : Mask} (inc : le s t) : sub (formula42 s) (formula42 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula42]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap42 : caps false true true .middle .first formula42 := by
  unfold caps
  decide +kernel

theorem point42 : pointwise false true true .middle .first formula42 := by
  unfold pointwise
  decide +kernel

theorem mono43 {s t : Mask} (inc : le s t) : sub (formula43 s) (formula43 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula43]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap43 : caps false true true .middle .middle formula43 := by
  unfold caps
  decide +kernel

theorem point43 : pointwise false true true .middle .middle formula43 := by
  unfold pointwise
  decide +kernel

theorem mono44 {s t : Mask} (inc : le s t) : sub (formula44 s) (formula44 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula44]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap44 : caps false true true .middle .last formula44 := by
  unfold caps
  decide +kernel

theorem point44 : pointwise false true true .middle .last formula44 := by
  unfold pointwise
  decide +kernel

theorem mono45 {s t : Mask} (inc : le s t) : sub (formula45 s) (formula45 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula45]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap45 : caps false true true .last .first formula45 := by
  unfold caps
  decide +kernel

theorem point45 : pointwise false true true .last .first formula45 := by
  unfold pointwise
  decide +kernel

theorem mono46 {s t : Mask} (inc : le s t) : sub (formula46 s) (formula46 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula46]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap46 : caps true true true .first .first formula46 := by
  unfold caps
  decide +kernel

theorem point46 : pointwise true true true .first .first formula46 := by
  unfold pointwise
  decide +kernel

theorem mono47 {s t : Mask} (inc : le s t) : sub (formula47 s) (formula47 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula47]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap47 : caps true true true .first .middle formula47 := by
  unfold caps
  decide +kernel

theorem point47 : pointwise true true true .first .middle formula47 := by
  unfold pointwise
  decide +kernel

end RA.Basin
