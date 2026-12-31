import RestrictedAddition.BasinTable0
import RestrictedAddition.BasinTable1
import RestrictedAddition.BasinTable2
import RestrictedAddition.BasinTable3
import RestrictedAddition.BasinTable4
import RestrictedAddition.BasinTable5
import RestrictedAddition.BasinTable6
import RestrictedAddition.BasinTable7
import RestrictedAddition.BasinTable8

namespace RA.Basin
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem layer_mono (f g h : Bool) (cd db : Target) {s t : Mask} (inc : le s t) :
    sub (layer f g h cd db s) (layer f g h cd db t) := by
  cases f <;> cases g <;> cases h <;> cases cd <;> cases db
  · exact mono0 inc
  · exact mono1 inc
  · exact mono2 inc
  · exact mono3 inc
  · exact ⟨id,id,id,id⟩
  · exact ⟨id,id,id,id⟩
  · exact mono4 inc
  · exact ⟨id,id,id,id⟩
  · exact ⟨id,id,id,id⟩
  · exact mono24 inc
  · exact mono25 inc
  · exact mono26 inc
  · exact mono27 inc
  · exact mono28 inc
  · exact mono29 inc
  · exact mono30 inc
  · exact ⟨id,id,id,id⟩
  · exact ⟨id,id,id,id⟩
  · exact mono12 inc
  · exact mono13 inc
  · exact mono14 inc
  · exact mono15 inc
  · exact ⟨id,id,id,id⟩
  · exact ⟨id,id,id,id⟩
  · exact mono16 inc
  · exact ⟨id,id,id,id⟩
  · exact ⟨id,id,id,id⟩
  · exact mono39 inc
  · exact mono40 inc
  · exact mono41 inc
  · exact mono42 inc
  · exact mono43 inc
  · exact mono44 inc
  · exact mono45 inc
  · exact ⟨id,id,id,id⟩
  · exact ⟨id,id,id,id⟩
  · exact mono5 inc
  · exact mono6 inc
  · exact mono7 inc
  · exact mono8 inc
  · exact mono9 inc
  · exact ⟨id,id,id,id⟩
  · exact mono10 inc
  · exact mono11 inc
  · exact ⟨id,id,id,id⟩
  · exact mono31 inc
  · exact mono32 inc
  · exact mono33 inc
  · exact mono34 inc
  · exact mono35 inc
  · exact mono36 inc
  · exact mono37 inc
  · exact mono38 inc
  · exact ⟨id,id,id,id⟩
  · exact mono17 inc
  · exact mono18 inc
  · exact mono19 inc
  · exact mono20 inc
  · exact mono21 inc
  · exact ⟨id,id,id,id⟩
  · exact mono22 inc
  · exact mono23 inc
  · exact ⟨id,id,id,id⟩
  · exact mono46 inc
  · exact mono47 inc
  · exact mono48 inc
  · exact mono49 inc
  · exact mono50 inc
  · exact mono51 inc
  · exact mono52 inc
  · exact mono53 inc
  · exact ⟨id,id,id,id⟩

theorem layer_cap (f g h : Bool) (cd db : Target) (s : Mask) :
    ((layer f g h cd db s).a → 1 ≤ count (ban f g h cd db s)) ∧
    ((layer f g h cd db s).b → (if early f db then 4 else 2) ≤ count (ban f g h cd db s)) ∧
    ((layer f g h cd db s).c → (if early f db then 2 else 3) ≤ count (ban f g h cd db s)) ∧
    ((layer f g h cd db s).d → (if early f db then 3 else 4) ≤ count (ban f g h cd db s)) := by
  cases f <;> cases g <;> cases h <;> cases cd <;> cases db
  · exact cap0 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap1 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap2 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap3 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · simp [layer]
  · exact cap4 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · simp [layer]
  · exact cap24 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap25 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap26 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap27 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap28 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap29 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap30 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · simp [layer]
  · exact cap12 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap13 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap14 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap15 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · simp [layer]
  · exact cap16 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · simp [layer]
  · exact cap39 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap40 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap41 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap42 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap43 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap44 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap45 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · simp [layer]
  · exact cap5 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap6 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap7 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap8 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap9 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · exact cap10 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap11 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · exact cap31 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap32 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap33 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap34 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap35 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap36 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap37 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap38 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · exact cap17 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap18 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap19 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap20 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap21 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · exact cap22 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap23 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]
  · exact cap46 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap47 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap48 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap49 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap50 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap51 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap52 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · exact cap53 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y
  · simp [layer]

theorem layer_point (f g h : Bool) (cd db : Target)
    (ok : early f db = false → early h cd = true) (s : Mask) (k : Out) :
    count (parents f g h cd db s k) +
        newCost (layer f g h cd db (more f g h cd db s k)) k ≤
      count (layer f g h cd db s) := by
  cases f <;> cases g <;> cases h <;> cases cd <;> cases db
  · exact point0 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point1 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point2 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point3 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact Bool.noConfusion (ok rfl)
  · exact point4 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact Bool.noConfusion (ok rfl)
  · exact point24 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point25 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point26 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point27 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point28 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point29 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point30 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact Bool.noConfusion (ok rfl)
  · exact point12 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point13 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point14 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point15 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact Bool.noConfusion (ok rfl)
  · exact point16 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact Bool.noConfusion (ok rfl)
  · exact point39 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point40 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point41 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point42 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point43 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point44 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point45 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact Bool.noConfusion (ok rfl)
  · exact point5 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point6 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point7 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point8 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point9 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact point10 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point11 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact point31 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point32 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point33 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point34 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point35 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point36 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point37 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point38 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact point17 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point18 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point19 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point20 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point21 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact point22 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point23 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)
  · exact point46 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point47 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point48 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point49 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point50 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point51 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point52 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact point53 s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d
  · exact Bool.noConfusion (ok rfl)

end RA.Basin
