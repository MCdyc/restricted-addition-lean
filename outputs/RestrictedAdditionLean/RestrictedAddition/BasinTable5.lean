import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono30 {s t : Mask} (inc : le s t) : sub (formula30 s) (formula30 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula30]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap30 : caps false false true .last .first formula30 := by
  unfold caps
  decide +kernel

theorem point30 : pointwise false false true .last .first formula30 := by
  unfold pointwise
  decide +kernel

theorem mono31 {s t : Mask} (inc : le s t) : sub (formula31 s) (formula31 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula31]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap31 : caps true false true .first .first formula31 := by
  unfold caps
  decide +kernel

theorem point31 : pointwise true false true .first .first formula31 := by
  unfold pointwise
  decide +kernel

theorem mono32 {s t : Mask} (inc : le s t) : sub (formula32 s) (formula32 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula32]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap32 : caps true false true .first .middle formula32 := by
  unfold caps
  decide +kernel

theorem point32 : pointwise true false true .first .middle formula32 := by
  unfold pointwise
  decide +kernel

theorem mono33 {s t : Mask} (inc : le s t) : sub (formula33 s) (formula33 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula33]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap33 : caps true false true .first .last formula33 := by
  unfold caps
  decide +kernel

theorem point33 : pointwise true false true .first .last formula33 := by
  unfold pointwise
  decide +kernel

theorem mono34 {s t : Mask} (inc : le s t) : sub (formula34 s) (formula34 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula34]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap34 : caps true false true .middle .first formula34 := by
  unfold caps
  decide +kernel

theorem point34 : pointwise true false true .middle .first formula34 := by
  unfold pointwise
  decide +kernel

theorem mono35 {s t : Mask} (inc : le s t) : sub (formula35 s) (formula35 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula35]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap35 : caps true false true .middle .middle formula35 := by
  unfold caps
  decide +kernel

theorem point35 : pointwise true false true .middle .middle formula35 := by
  unfold pointwise
  decide +kernel

end RA.Basin
