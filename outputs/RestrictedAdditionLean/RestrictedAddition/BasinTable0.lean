import RestrictedAddition.BasinForms

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem mono0 {s t : Mask} (inc : le s t) : sub (formula0 s) (formula0 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula0]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap0 : caps false false false .first .first formula0 := by
  unfold caps
  decide +kernel

theorem point0 : pointwise false false false .first .first formula0 := by
  unfold pointwise
  decide +kernel

theorem mono1 {s t : Mask} (inc : le s t) : sub (formula1 s) (formula1 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula1]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap1 : caps false false false .first .middle formula1 := by
  unfold caps
  decide +kernel

theorem point1 : pointwise false false false .first .middle formula1 := by
  unfold pointwise
  decide +kernel

theorem mono2 {s t : Mask} (inc : le s t) : sub (formula2 s) (formula2 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula2]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap2 : caps false false false .first .last formula2 := by
  unfold caps
  decide +kernel

theorem point2 : pointwise false false false .first .last formula2 := by
  unfold pointwise
  decide +kernel

theorem mono3 {s t : Mask} (inc : le s t) : sub (formula3 s) (formula3 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula3]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap3 : caps false false false .middle .first formula3 := by
  unfold caps
  decide +kernel

theorem point3 : pointwise false false false .middle .first formula3 := by
  unfold pointwise
  decide +kernel

theorem mono4 {s t : Mask} (inc : le s t) : sub (formula4 s) (formula4 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula4]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap4 : caps false false false .last .first formula4 := by
  unfold caps
  decide +kernel

theorem point4 : pointwise false false false .last .first formula4 := by
  unfold pointwise
  decide +kernel

theorem mono5 {s t : Mask} (inc : le s t) : sub (formula5 s) (formula5 t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  simp only [sub,formula5]
  repeat' first | apply And.intro | apply bit_or_mono | apply bit_and_mono | assumption | exact id

theorem cap5 : caps true false false .first .first formula5 := by
  unfold caps
  decide +kernel

theorem point5 : pointwise true false false .first .first formula5 := by
  unfold pointwise
  decide +kernel

end RA.Basin
