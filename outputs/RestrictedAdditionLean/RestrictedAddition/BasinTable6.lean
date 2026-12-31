import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono36 {s t : Mask} (inc : le s t) : sub (formula36 s) (formula36 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula36]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap36 : caps true false true .middle .last formula36 := by
  unfold caps
  decide +kernel

theorem point36 : pointwise true false true .middle .last formula36 := by
  unfold pointwise
  decide +kernel

theorem mono37 {s t : Mask} (inc : le s t) : sub (formula37 s) (formula37 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula37]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap37 : caps true false true .last .first formula37 := by
  unfold caps
  decide +kernel

theorem point37 : pointwise true false true .last .first formula37 := by
  unfold pointwise
  decide +kernel

theorem mono38 {s t : Mask} (inc : le s t) : sub (formula38 s) (formula38 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula38]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap38 : caps true false true .last .middle formula38 := by
  unfold caps
  decide +kernel

theorem point38 : pointwise true false true .last .middle formula38 := by
  unfold pointwise
  decide +kernel

theorem mono39 {s t : Mask} (inc : le s t) : sub (formula39 s) (formula39 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula39]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap39 : caps false true true .first .first formula39 := by
  unfold caps
  decide +kernel

theorem point39 : pointwise false true true .first .first formula39 := by
  unfold pointwise
  decide +kernel

theorem mono40 {s t : Mask} (inc : le s t) : sub (formula40 s) (formula40 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula40]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap40 : caps false true true .first .middle formula40 := by
  unfold caps
  decide +kernel

theorem point40 : pointwise false true true .first .middle formula40 := by
  unfold pointwise
  decide +kernel

theorem mono41 {s t : Mask} (inc : le s t) : sub (formula41 s) (formula41 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula41]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap41 : caps false true true .first .last formula41 := by
  unfold caps
  decide +kernel

theorem point41 : pointwise false true true .first .last formula41 := by
  unfold pointwise
  decide +kernel

end RA.Basin
