import RestrictedAddition.SpireBits

namespace RA.Spire
open Packed

local instance : HAnd Bool Bool Bool := ⟨Bool.and⟩
local instance : HOr Bool Bool Bool := ⟨Bool.or⟩

/-- Each expression works either on one Boolean assignment or on
packed columns containing every assignment at once. -/
def formula {α : Type} [HAnd α α α] [HOr α α α] (mode : Mode) (h : Bool)
    (m : Input α) : Bits α :=
  match mode, h with
  | .abP0, false =>
    ⟨m.r ||| (m.q &&& m.s) ||| (m.p &&& m.s &&& m.t) ||| (m.p &&& m.u &&& m.v) ||| (m.q &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.q &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.t &&& m.y) |||
      (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.j) ||| (m.p &&& m.u &&& m.w &&& m.j) |||
      (m.q &&& m.u &&& m.w &&& m.j) ||| (m.p &&& m.u &&& m.x &&& m.j) ||| (m.q &&& m.u &&& m.x &&& m.j) |||
      (m.p &&& m.u &&& m.y &&& m.j) ||| (m.q &&& m.u &&& m.y &&& m.j),
     m.q ||| (m.p &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) |||
      (m.t &&& m.v) ||| (m.p &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) |||
      (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| (m.p &&& m.j) ||| (m.u &&& m.j) |||
      (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j),
     m.p ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) ||| (m.u &&& m.s &&& m.t) ||| (m.p &&& m.t &&& m.v) |||
      (m.q &&& m.t &&& m.v) ||| (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) |||
      (m.p &&& m.u &&& m.w) ||| (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) ||| (m.u &&& m.s &&& m.w) |||
      (m.p &&& m.t &&& m.w) ||| (m.q &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) |||
      (m.p &&& m.v &&& m.w) ||| (m.q &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) ||| (m.s &&& m.v &&& m.w) |||
      (m.p &&& m.x) ||| (m.q &&& m.u &&& m.x) ||| (m.u &&& m.s &&& m.x) ||| (m.q &&& m.t &&& m.x) |||
      (m.u &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) ||| (m.q &&& m.v &&& m.x) ||| (m.u &&& m.v &&& m.x) |||
      (m.s &&& m.v &&& m.x) ||| m.y ||| (m.p &&& m.u &&& m.j) ||| (m.q &&& m.u &&& m.j) |||
      (m.u &&& m.s &&& m.j) ||| (m.v &&& m.j) ||| (m.p &&& m.w &&& m.j) ||| (m.q &&& m.w &&& m.j) |||
      (m.u &&& m.w &&& m.j) ||| (m.s &&& m.w &&& m.j) ||| (m.q &&& m.x &&& m.j) ||| (m.u &&& m.x &&& m.j) |||
      (m.s &&& m.x &&& m.j)⟩
  | .abP0, true =>
    ⟨m.r ||| (m.q &&& m.s) ||| (m.p &&& m.s &&& m.t) ||| (m.p &&& m.u &&& m.v) ||| (m.q &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.q &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.t &&& m.y) |||
      (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.j) ||| (m.p &&& m.u &&& m.w &&& m.j) |||
      (m.q &&& m.u &&& m.w &&& m.j) ||| (m.p &&& m.u &&& m.x &&& m.j) ||| (m.q &&& m.u &&& m.x &&& m.j) |||
      (m.p &&& m.u &&& m.y &&& m.j) ||| (m.q &&& m.u &&& m.y &&& m.j),
     m.q ||| (m.p &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) |||
      (m.t &&& m.v) ||| (m.p &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) |||
      (m.p &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| (m.p &&& m.j) ||| (m.u &&& m.j) |||
      (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j),
     m.p ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) ||| (m.u &&& m.s &&& m.t) ||| (m.p &&& m.t &&& m.v) |||
      (m.q &&& m.t &&& m.v) ||| (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) |||
      (m.p &&& m.u &&& m.w) ||| (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) ||| (m.u &&& m.s &&& m.w) |||
      (m.p &&& m.t &&& m.w) ||| (m.q &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) |||
      (m.p &&& m.v &&& m.w) ||| (m.q &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) ||| (m.s &&& m.v &&& m.w) |||
      (m.p &&& m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.p &&& m.s &&& m.x) ||| (m.p &&& m.t &&& m.x) |||
      (m.q &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) ||| (m.p &&& m.v &&& m.x) ||| (m.q &&& m.v &&& m.x) |||
      (m.s &&& m.v &&& m.x) ||| m.y ||| (m.p &&& m.u &&& m.j) ||| (m.q &&& m.u &&& m.j) |||
      (m.u &&& m.s &&& m.j) ||| (m.v &&& m.j) ||| (m.p &&& m.w &&& m.j) ||| (m.q &&& m.w &&& m.j) |||
      (m.u &&& m.w &&& m.j) ||| (m.s &&& m.w &&& m.j) ||| (m.p &&& m.x &&& m.j) ||| (m.q &&& m.x &&& m.j) |||
      (m.s &&& m.x &&& m.j)⟩
  | .abP1, false =>
    ⟨m.r ||| (m.q &&& m.t) ||| (m.p &&& m.s &&& m.t) ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.x) |||
      (m.p &&& m.u &&& m.t &&& m.y) ||| (m.q &&& m.j) ||| (m.p &&& m.s &&& m.j) |||
      (m.p &&& m.u &&& m.w &&& m.j) ||| (m.p &&& m.u &&& m.x &&& m.j) ||| (m.p &&& m.u &&& m.y &&& m.j),
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.u &&& m.t) |||
      (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) ||| (m.q &&& m.w) |||
      (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.q &&& m.x) ||| (m.u &&& m.x) |||
      (m.t &&& m.x) ||| (m.v &&& m.x) ||| (m.p &&& m.j) ||| (m.u &&& m.j) ||| (m.t &&& m.j) |||
      (m.w &&& m.j) ||| (m.x &&& m.j),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u &&& m.t) ||| (m.p &&& m.t &&& m.v) ||| (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) |||
      (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) ||| (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) |||
      (m.q &&& m.s &&& m.w) ||| (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) |||
      (m.p &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) ||| (m.s &&& m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.q &&& m.u &&& m.x) ||| (m.q &&& m.s &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) |||
      (m.u &&& m.v &&& m.x) ||| (m.s &&& m.v &&& m.x) ||| m.y ||| (m.p &&& m.u &&& m.j) ||| (m.v &&& m.j) |||
      (m.p &&& m.w &&& m.j) ||| (m.u &&& m.w &&& m.j) ||| (m.s &&& m.w &&& m.j) ||| (m.u &&& m.x &&& m.j) |||
      (m.s &&& m.x &&& m.j)⟩
  | .abQ, false =>
    ⟨m.r ||| (m.p &&& m.s &&& m.t) ||| (m.q &&& m.s &&& m.t) ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.t &&& m.y) |||
      (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.w &&& m.j) ||| (m.q &&& m.u &&& m.w &&& m.j) |||
      (m.p &&& m.s &&& m.w &&& m.j) ||| (m.q &&& m.s &&& m.w &&& m.j) ||| (m.q &&& m.x &&& m.j) |||
      (m.p &&& m.u &&& m.x &&& m.j) ||| (m.p &&& m.s &&& m.x &&& m.j) ||| (m.q &&& m.y &&& m.j) |||
      (m.p &&& m.u &&& m.y &&& m.j) ||| (m.p &&& m.s &&& m.y &&& m.j),
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.q &&& m.t) |||
      (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) |||
      (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.w &&& m.x) ||| (m.p &&& m.j) ||| (m.u &&& m.j) |||
      (m.t &&& m.j) ||| (m.w &&& m.j),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.q &&& m.t) ||| (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) ||| (m.p &&& m.t &&& m.v) |||
      (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) |||
      (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) ||| (m.q &&& m.s &&& m.w) ||| (m.p &&& m.t &&& m.w) |||
      (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) ||| (m.p &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) |||
      (m.s &&& m.v &&& m.w) ||| (m.q &&& m.x) ||| (m.p &&& m.u &&& m.x) ||| (m.p &&& m.s &&& m.x) |||
      (m.p &&& m.t &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) ||| (m.v &&& m.x) ||| m.y |||
      (m.q &&& m.j) ||| (m.p &&& m.u &&& m.j) ||| (m.p &&& m.s &&& m.j) ||| (m.p &&& m.t &&& m.j) |||
      (m.v &&& m.j) ||| (m.p &&& m.w &&& m.j) ||| (m.u &&& m.w &&& m.j) ||| (m.s &&& m.w &&& m.j) |||
      (m.x &&& m.j)⟩
  | .abP1, true =>
    ⟨m.r ||| (m.q &&& m.t) ||| (m.p &&& m.s &&& m.t) ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.x) |||
      (m.p &&& m.u &&& m.t &&& m.y) ||| (m.q &&& m.j) ||| (m.p &&& m.s &&& m.j) |||
      (m.p &&& m.u &&& m.w &&& m.j) ||| (m.p &&& m.u &&& m.x &&& m.j) ||| (m.p &&& m.u &&& m.y &&& m.j),
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.u &&& m.t) |||
      (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) ||| (m.q &&& m.w) |||
      (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) ||| (m.q &&& m.x) |||
      (m.t &&& m.x) ||| (m.v &&& m.x) ||| (m.p &&& m.j) ||| (m.u &&& m.j) ||| (m.t &&& m.j) |||
      (m.w &&& m.j) ||| (m.x &&& m.j),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u &&& m.t) ||| (m.p &&& m.t &&& m.v) ||| (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) |||
      (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) ||| (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) |||
      (m.q &&& m.s &&& m.w) ||| (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) |||
      (m.p &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) ||| (m.s &&& m.v &&& m.w) ||| (m.p &&& m.q &&& m.x) |||
      (m.u &&& m.x) ||| (m.p &&& m.s &&& m.x) ||| (m.q &&& m.s &&& m.x) ||| (m.p &&& m.t &&& m.x) |||
      (m.s &&& m.t &&& m.x) ||| (m.p &&& m.v &&& m.x) ||| (m.s &&& m.v &&& m.x) ||| m.y |||
      (m.p &&& m.u &&& m.j) ||| (m.v &&& m.j) ||| (m.p &&& m.w &&& m.j) ||| (m.u &&& m.w &&& m.j) |||
      (m.s &&& m.w &&& m.j) ||| (m.p &&& m.x &&& m.j) ||| (m.s &&& m.x &&& m.j)⟩
  | .abQ, true =>
    ⟨m.r ||| (m.p &&& m.s &&& m.t) ||| (m.q &&& m.s &&& m.t) ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.t &&& m.y) |||
      (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.w &&& m.j) ||| (m.q &&& m.u &&& m.w &&& m.j) |||
      (m.p &&& m.s &&& m.w &&& m.j) ||| (m.q &&& m.s &&& m.w &&& m.j) ||| (m.p &&& m.u &&& m.x &&& m.j) |||
      (m.q &&& m.u &&& m.x &&& m.j) ||| (m.p &&& m.s &&& m.x &&& m.j) ||| (m.q &&& m.s &&& m.x &&& m.j) |||
      (m.q &&& m.y &&& m.j) ||| (m.p &&& m.u &&& m.y &&& m.j) ||| (m.p &&& m.s &&& m.y &&& m.j),
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.q &&& m.t) |||
      (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) |||
      (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.q &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| (m.p &&& m.j) ||| (m.u &&& m.j) |||
      (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.q &&& m.t) ||| (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) ||| (m.p &&& m.t &&& m.v) |||
      (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) |||
      (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) ||| (m.q &&& m.s &&& m.w) ||| (m.p &&& m.t &&& m.w) |||
      (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) ||| (m.p &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) |||
      (m.s &&& m.v &&& m.w) ||| (m.p &&& m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.p &&& m.s &&& m.x) |||
      (m.q &&& m.s &&& m.x) ||| (m.p &&& m.t &&& m.x) ||| (m.q &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) |||
      (m.p &&& m.v &&& m.x) ||| (m.s &&& m.v &&& m.x) ||| (m.t &&& m.v &&& m.x) ||| m.y ||| (m.q &&& m.j) |||
      (m.p &&& m.u &&& m.j) ||| (m.p &&& m.s &&& m.j) ||| (m.p &&& m.t &&& m.j) ||| (m.v &&& m.j) |||
      (m.p &&& m.w &&& m.j) ||| (m.u &&& m.w &&& m.j) ||| (m.s &&& m.w &&& m.j) ||| (m.p &&& m.x &&& m.j) |||
      (m.s &&& m.x &&& m.j)⟩
  | .ba0, false =>
    ⟨m.r ||| (m.q &&& m.s) ||| (m.q &&& m.u &&& m.v) ||| (m.p &&& m.s &&& m.v) |||
      (m.p &&& m.u &&& m.t &&& m.v) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.q &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.s &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.v &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.x) |||
      (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.s &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.v &&& m.x) |||
      (m.p &&& m.u &&& m.t &&& m.y) ||| (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.t &&& m.y) |||
      (m.p &&& m.u &&& m.v &&& m.y) ||| (m.p &&& m.v &&& m.j) ||| (m.q &&& m.v &&& m.j) |||
      (m.p &&& m.t &&& m.w &&& m.j) ||| (m.q &&& m.t &&& m.w &&& m.j) ||| (m.p &&& m.t &&& m.x &&& m.j) |||
      (m.q &&& m.t &&& m.x &&& m.j) ||| (m.p &&& m.t &&& m.y &&& m.j) ||| (m.q &&& m.t &&& m.y &&& m.j),
     m.q ||| m.s ||| (m.p &&& m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.p &&& m.u &&& m.w) |||
      (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.x) ||| (m.p &&& m.t &&& m.x) |||
      (m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.y) ||| (m.p &&& m.t &&& m.y) ||| (m.u &&& m.t &&& m.y) |||
      (m.p &&& m.j) ||| (m.v &&& m.j) ||| (m.t &&& m.w &&& m.j) ||| (m.t &&& m.x &&& m.j) |||
      (m.t &&& m.y &&& m.j),
     m.p ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u) ||| (m.p &&& m.t) ||| (m.u &&& m.t) ||| (m.u &&& m.s &&& m.v) ||| (m.t &&& m.v) |||
      (m.p &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| m.y ||| (m.u &&& m.j) ||| (m.t &&& m.j) |||
      (m.w &&& m.j) ||| (m.x &&& m.j)⟩
  | .ba0, true =>
    ⟨m.r ||| (m.q &&& m.s) ||| (m.q &&& m.u &&& m.v) ||| (m.p &&& m.s &&& m.v) |||
      (m.p &&& m.u &&& m.t &&& m.v) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.q &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.s &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.v &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.x) |||
      (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.s &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.v &&& m.x) |||
      (m.p &&& m.u &&& m.t &&& m.y) ||| (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.t &&& m.y) |||
      (m.p &&& m.u &&& m.v &&& m.y) ||| (m.p &&& m.v &&& m.j) ||| (m.q &&& m.v &&& m.j) |||
      (m.p &&& m.t &&& m.w &&& m.j) ||| (m.q &&& m.t &&& m.w &&& m.j) ||| (m.p &&& m.t &&& m.x &&& m.j) |||
      (m.q &&& m.t &&& m.x &&& m.j) ||| (m.p &&& m.t &&& m.y &&& m.j) ||| (m.q &&& m.t &&& m.y &&& m.j),
     m.q ||| m.s ||| (m.p &&& m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.p &&& m.u &&& m.w) |||
      (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.x) ||| (m.p &&& m.t &&& m.x) |||
      (m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.y) ||| (m.p &&& m.t &&& m.y) ||| (m.u &&& m.t &&& m.y) |||
      (m.p &&& m.j) ||| (m.v &&& m.j) ||| (m.t &&& m.w &&& m.j) ||| (m.t &&& m.x &&& m.j) |||
      (m.t &&& m.y &&& m.j),
     m.p ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u) ||| (m.p &&& m.t) ||| (m.u &&& m.t) ||| (m.u &&& m.s &&& m.v) ||| (m.t &&& m.v) |||
      (m.p &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| m.y ||| (m.u &&& m.j) ||| (m.t &&& m.j) |||
      (m.w &&& m.j) ||| (m.x &&& m.j)⟩
  | .ba1, false =>
    ⟨m.r ||| (m.q &&& m.u &&& m.s) ||| (m.q &&& m.v) ||| (m.p &&& m.s &&& m.v) |||
      (m.p &&& m.u &&& m.t &&& m.v) ||| (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.s &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.v &&& m.w) ||| (m.q &&& m.t &&& m.x) |||
      (m.p &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.s &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.v &&& m.x) |||
      (m.q &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.t &&& m.y) |||
      (m.p &&& m.u &&& m.v &&& m.y) ||| (m.p &&& m.v &&& m.j) ||| (m.p &&& m.t &&& m.w &&& m.j) |||
      (m.p &&& m.t &&& m.x &&& m.j) ||| (m.p &&& m.t &&& m.y &&& m.j),
     (m.p &&& m.q) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) |||
      (m.p &&& m.u &&& m.w) ||| (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.x) |||
      (m.p &&& m.t &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.y) ||| (m.p &&& m.t &&& m.y) |||
      (m.u &&& m.t &&& m.y) ||| (m.p &&& m.j) ||| (m.q &&& m.j) ||| (m.v &&& m.j) ||| (m.t &&& m.w &&& m.j) |||
      (m.t &&& m.x &&& m.j) ||| (m.t &&& m.y &&& m.j),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u) ||| (m.p &&& m.t) ||| (m.q &&& m.t) ||| (m.u &&& m.t) ||| (m.u &&& m.s &&& m.v) |||
      (m.t &&& m.v) ||| (m.p &&& m.w) ||| (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) |||
      (m.v &&& m.w) ||| (m.p &&& m.x) ||| (m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.t &&& m.x) |||
      (m.v &&& m.x) ||| m.y ||| (m.u &&& m.j) ||| (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j)⟩
  | .ba1, true =>
    ⟨m.r ||| (m.q &&& m.u &&& m.s) ||| (m.q &&& m.v) ||| (m.p &&& m.s &&& m.v) |||
      (m.p &&& m.u &&& m.t &&& m.v) ||| (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.s &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.v &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.x) |||
      (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.s &&& m.t &&& m.x) ||| (m.q &&& m.s &&& m.t &&& m.x) |||
      (m.p &&& m.u &&& m.v &&& m.x) ||| (m.q &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.t &&& m.y) |||
      (m.p &&& m.s &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.v &&& m.y) ||| (m.p &&& m.v &&& m.j) |||
      (m.p &&& m.t &&& m.w &&& m.j) ||| (m.p &&& m.t &&& m.x &&& m.j) ||| (m.q &&& m.t &&& m.x &&& m.j) |||
      (m.p &&& m.t &&& m.y &&& m.j),
     (m.p &&& m.q) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) |||
      (m.p &&& m.u &&& m.w) ||| (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.x) |||
      (m.p &&& m.t &&& m.x) ||| (m.q &&& m.t &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.t &&& m.v &&& m.x) |||
      (m.p &&& m.u &&& m.y) ||| (m.p &&& m.t &&& m.y) ||| (m.u &&& m.t &&& m.y) ||| (m.q &&& m.x &&& m.y) |||
      (m.t &&& m.x &&& m.y) ||| (m.v &&& m.x &&& m.y) ||| (m.p &&& m.j) ||| (m.q &&& m.j) ||| (m.v &&& m.j) |||
      (m.t &&& m.w &&& m.j) ||| (m.t &&& m.x &&& m.j) ||| (m.t &&& m.y &&& m.j),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j,
     (m.p &&& m.u) ||| (m.p &&& m.t) ||| (m.q &&& m.t) ||| (m.u &&& m.t) ||| (m.u &&& m.s &&& m.v) |||
      (m.t &&& m.v) ||| (m.p &&& m.w) ||| (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) |||
      (m.v &&& m.w) ||| (m.p &&& m.x) ||| (m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.t &&& m.x) |||
      (m.v &&& m.x) ||| m.y ||| (m.u &&& m.j) ||| (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j)⟩
  | .ac, false =>
    ⟨m.r ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) ||| (m.p &&& m.s &&& m.t &&& m.v) |||
      (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.p &&& m.s &&& m.t &&& m.w) |||
      (m.p &&& m.s &&& m.v &&& m.w) ||| (m.q &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.t &&& m.x) |||
      (m.p &&& m.s &&& m.t &&& m.x) ||| (m.p &&& m.s &&& m.v &&& m.x) ||| (m.q &&& m.t &&& m.y) |||
      (m.p &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.v &&& m.y) |||
      (m.p &&& m.t &&& m.v &&& m.j) ||| (m.p &&& m.t &&& m.w &&& m.j) ||| (m.p &&& m.v &&& m.w &&& m.j) |||
      (m.p &&& m.t &&& m.x &&& m.j) ||| (m.p &&& m.v &&& m.x &&& m.j) ||| (m.p &&& m.t &&& m.y &&& m.j) |||
      (m.p &&& m.v &&& m.y &&& m.j) ||| (m.s &&& m.v &&& m.k) ||| (m.u &&& m.t &&& m.v &&& m.k) |||
      (m.u &&& m.t &&& m.w &&& m.k) ||| (m.s &&& m.t &&& m.w &&& m.k) ||| (m.u &&& m.v &&& m.w &&& m.k) |||
      (m.u &&& m.t &&& m.x &&& m.k) ||| (m.s &&& m.t &&& m.x &&& m.k) ||| (m.u &&& m.v &&& m.x &&& m.k) |||
      (m.u &&& m.t &&& m.y &&& m.k) ||| (m.s &&& m.t &&& m.y &&& m.k) ||| (m.u &&& m.v &&& m.y &&& m.k) |||
      (m.v &&& m.j &&& m.k) ||| (m.t &&& m.w &&& m.j &&& m.k) ||| (m.t &&& m.x &&& m.j &&& m.k) |||
      (m.t &&& m.y &&& m.j &&& m.k),
     m.s ||| (m.p &&& m.q &&& m.t) ||| (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) |||
      (m.p &&& m.t &&& m.v) ||| (m.u &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) |||
      (m.q &&& m.u &&& m.w) ||| (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.p &&& m.v &&& m.w) |||
      (m.u &&& m.v &&& m.w) ||| (m.p &&& m.q &&& m.x) ||| (m.p &&& m.u &&& m.x) ||| (m.q &&& m.u &&& m.x) |||
      (m.p &&& m.t &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.p &&& m.v &&& m.x) ||| (m.u &&& m.v &&& m.x) |||
      (m.p &&& m.q &&& m.y) ||| (m.p &&& m.u &&& m.y) ||| (m.q &&& m.u &&& m.y) ||| (m.p &&& m.t &&& m.y) |||
      (m.u &&& m.t &&& m.y) ||| (m.p &&& m.v &&& m.y) ||| (m.u &&& m.v &&& m.y) ||| (m.p &&& m.j) |||
      (m.q &&& m.j) ||| (m.v &&& m.j) ||| (m.t &&& m.w &&& m.j) ||| (m.t &&& m.x &&& m.j) |||
      (m.t &&& m.y &&& m.j) ||| (m.q &&& m.k) ||| (m.u &&& m.k) ||| (m.v &&& m.k) ||| (m.t &&& m.w &&& m.k) |||
      (m.t &&& m.x &&& m.k) ||| (m.t &&& m.y &&& m.k) ||| (m.j &&& m.k),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j ||| m.k,
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| (m.p &&& m.t) ||| (m.q &&& m.t) |||
      (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) |||
      (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| m.y ||| (m.u &&& m.j) |||
      (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j) ||| (m.p &&& m.k) ||| (m.u &&& m.s &&& m.k) |||
      (m.t &&& m.k) ||| (m.w &&& m.k) ||| (m.x &&& m.k)⟩
  | .ca, false =>
    ⟨m.r ||| (m.p &&& m.s &&& m.t) ||| (m.q &&& m.s &&& m.t) ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.q &&& m.t &&& m.x) ||| (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) |||
      (m.p &&& m.q &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.t &&& m.y) ||| (m.q &&& m.u &&& m.t &&& m.y) |||
      (m.p &&& m.v &&& m.j) ||| (m.p &&& m.t &&& m.w &&& m.j) ||| (m.p &&& m.t &&& m.x &&& m.j) |||
      (m.q &&& m.t &&& m.x &&& m.j) ||| (m.p &&& m.t &&& m.y &&& m.j) ||| (m.q &&& m.t &&& m.y &&& m.j) |||
      (m.p &&& m.s &&& m.k) ||| (m.p &&& m.u &&& m.w &&& m.k) ||| (m.q &&& m.u &&& m.w &&& m.k) |||
      (m.q &&& m.s &&& m.w &&& m.k) ||| (m.q &&& m.x &&& m.k) ||| (m.p &&& m.u &&& m.x &&& m.k) |||
      (m.q &&& m.y &&& m.k) ||| (m.p &&& m.u &&& m.y &&& m.k) ||| (m.p &&& m.w &&& m.j &&& m.k) |||
      (m.q &&& m.w &&& m.j &&& m.k) ||| (m.p &&& m.x &&& m.j &&& m.k) ||| (m.p &&& m.y &&& m.j &&& m.k),
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.q &&& m.t) |||
      (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) |||
      (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.w &&& m.x) ||| (m.p &&& m.j) ||| (m.q &&& m.j) |||
      (m.t &&& m.j) ||| (m.v &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j) ||| (m.p &&& m.k) |||
      (m.u &&& m.k) ||| (m.t &&& m.k) ||| (m.w &&& m.k) ||| (m.j &&& m.k),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j ||| m.k,
     (m.p &&& m.q &&& m.t) ||| (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) ||| (m.p &&& m.t &&& m.v) |||
      (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) |||
      (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) ||| (m.q &&& m.s &&& m.w) ||| (m.p &&& m.t &&& m.w) |||
      (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) ||| (m.p &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) |||
      (m.s &&& m.v &&& m.w) ||| (m.q &&& m.x) ||| (m.p &&& m.u &&& m.x) ||| (m.p &&& m.s &&& m.x) |||
      (m.p &&& m.t &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) ||| (m.v &&& m.x) ||| m.y |||
      (m.p &&& m.t &&& m.j) ||| (m.q &&& m.t &&& m.j) ||| (m.t &&& m.v &&& m.j) ||| (m.p &&& m.w &&& m.j) |||
      (m.q &&& m.w &&& m.j) ||| (m.t &&& m.w &&& m.j) ||| (m.v &&& m.w &&& m.j) ||| (m.p &&& m.x &&& m.j) |||
      (m.t &&& m.x &&& m.j) ||| (m.q &&& m.k) ||| (m.p &&& m.u &&& m.k) ||| (m.v &&& m.k) |||
      (m.p &&& m.w &&& m.k) ||| (m.u &&& m.w &&& m.k) ||| (m.s &&& m.w &&& m.k) ||| (m.x &&& m.k) |||
      (m.p &&& m.j &&& m.k) ||| (m.w &&& m.j &&& m.k)⟩
  | .ac, true =>
    ⟨m.r ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) ||| (m.p &&& m.s &&& m.t &&& m.v) |||
      (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) ||| (m.p &&& m.s &&& m.t &&& m.w) |||
      (m.p &&& m.s &&& m.v &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) |||
      (m.p &&& m.s &&& m.t &&& m.x) ||| (m.q &&& m.s &&& m.t &&& m.x) ||| (m.p &&& m.s &&& m.v &&& m.x) |||
      (m.q &&& m.t &&& m.y) ||| (m.p &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.s &&& m.t &&& m.y) |||
      (m.p &&& m.s &&& m.v &&& m.y) ||| (m.p &&& m.t &&& m.v &&& m.j) ||| (m.p &&& m.t &&& m.w &&& m.j) |||
      (m.p &&& m.v &&& m.w &&& m.j) ||| (m.p &&& m.t &&& m.x &&& m.j) ||| (m.q &&& m.t &&& m.x &&& m.j) |||
      (m.p &&& m.v &&& m.x &&& m.j) ||| (m.p &&& m.t &&& m.y &&& m.j) ||| (m.p &&& m.v &&& m.y &&& m.j) |||
      (m.s &&& m.v &&& m.k) ||| (m.u &&& m.t &&& m.v &&& m.k) ||| (m.u &&& m.t &&& m.w &&& m.k) |||
      (m.s &&& m.t &&& m.w &&& m.k) ||| (m.u &&& m.v &&& m.w &&& m.k) ||| (m.u &&& m.t &&& m.x &&& m.k) |||
      (m.s &&& m.t &&& m.x &&& m.k) ||| (m.u &&& m.v &&& m.x &&& m.k) ||| (m.u &&& m.t &&& m.y &&& m.k) |||
      (m.s &&& m.t &&& m.y &&& m.k) ||| (m.u &&& m.v &&& m.y &&& m.k) ||| (m.v &&& m.j &&& m.k) |||
      (m.t &&& m.w &&& m.j &&& m.k) ||| (m.t &&& m.x &&& m.j &&& m.k) ||| (m.t &&& m.y &&& m.j &&& m.k),
     m.s ||| (m.p &&& m.q &&& m.t) ||| (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) |||
      (m.p &&& m.t &&& m.v) ||| (m.u &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) |||
      (m.q &&& m.u &&& m.w) ||| (m.p &&& m.t &&& m.w) ||| (m.u &&& m.t &&& m.w) ||| (m.p &&& m.v &&& m.w) |||
      (m.u &&& m.v &&& m.w) ||| (m.p &&& m.q &&& m.x) ||| (m.p &&& m.u &&& m.x) ||| (m.q &&& m.u &&& m.x) |||
      (m.p &&& m.t &&& m.x) ||| (m.q &&& m.t &&& m.x) ||| (m.u &&& m.t &&& m.x) ||| (m.p &&& m.v &&& m.x) |||
      (m.u &&& m.v &&& m.x) ||| (m.t &&& m.v &&& m.x) ||| (m.p &&& m.q &&& m.y) ||| (m.p &&& m.u &&& m.y) |||
      (m.q &&& m.u &&& m.y) ||| (m.p &&& m.t &&& m.y) ||| (m.u &&& m.t &&& m.y) ||| (m.p &&& m.v &&& m.y) |||
      (m.u &&& m.v &&& m.y) ||| (m.q &&& m.x &&& m.y) ||| (m.t &&& m.x &&& m.y) ||| (m.v &&& m.x &&& m.y) |||
      (m.p &&& m.j) ||| (m.q &&& m.j) ||| (m.v &&& m.j) ||| (m.t &&& m.w &&& m.j) ||| (m.t &&& m.x &&& m.j) |||
      (m.t &&& m.y &&& m.j) ||| (m.q &&& m.k) ||| (m.u &&& m.k) ||| (m.v &&& m.k) ||| (m.t &&& m.w &&& m.k) |||
      (m.t &&& m.x &&& m.k) ||| (m.t &&& m.y &&& m.k) ||| (m.j &&& m.k),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j ||| m.k,
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| (m.p &&& m.t) ||| (m.q &&& m.t) |||
      (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) |||
      (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| m.y ||| (m.u &&& m.j) |||
      (m.t &&& m.j) ||| (m.w &&& m.j) ||| (m.x &&& m.j) ||| (m.p &&& m.k) ||| (m.u &&& m.s &&& m.k) |||
      (m.t &&& m.k) ||| (m.w &&& m.k) ||| (m.x &&& m.k)⟩
  | .ca, true =>
    ⟨m.r ||| (m.p &&& m.s &&& m.t) ||| (m.q &&& m.s &&& m.t) ||| (m.q &&& m.v) ||| (m.p &&& m.u &&& m.v) |||
      (m.p &&& m.s &&& m.v) ||| (m.q &&& m.t &&& m.w) ||| (m.p &&& m.u &&& m.t &&& m.w) |||
      (m.p &&& m.u &&& m.t &&& m.x) ||| (m.q &&& m.u &&& m.t &&& m.x) ||| (m.p &&& m.q &&& m.t &&& m.y) |||
      (m.p &&& m.u &&& m.t &&& m.y) ||| (m.q &&& m.u &&& m.t &&& m.y) ||| (m.p &&& m.v &&& m.j) |||
      (m.p &&& m.t &&& m.w &&& m.j) ||| (m.p &&& m.t &&& m.x &&& m.j) ||| (m.q &&& m.t &&& m.x &&& m.j) |||
      (m.p &&& m.t &&& m.y &&& m.j) ||| (m.q &&& m.t &&& m.y &&& m.j) ||| (m.p &&& m.s &&& m.k) |||
      (m.p &&& m.u &&& m.w &&& m.k) ||| (m.q &&& m.u &&& m.w &&& m.k) ||| (m.q &&& m.s &&& m.w &&& m.k) |||
      (m.p &&& m.u &&& m.x &&& m.k) ||| (m.q &&& m.u &&& m.x &&& m.k) ||| (m.q &&& m.s &&& m.x &&& m.k) |||
      (m.q &&& m.y &&& m.k) ||| (m.p &&& m.u &&& m.y &&& m.k) ||| (m.p &&& m.w &&& m.j &&& m.k) |||
      (m.q &&& m.w &&& m.j &&& m.k) ||| (m.p &&& m.x &&& m.j &&& m.k) ||| (m.q &&& m.x &&& m.j &&& m.k) |||
      (m.p &&& m.y &&& m.j &&& m.k),
     (m.p &&& m.q) ||| (m.p &&& m.u) ||| (m.q &&& m.u) ||| m.s ||| (m.p &&& m.t) ||| (m.q &&& m.t) |||
      (m.u &&& m.t) ||| (m.p &&& m.v) ||| (m.u &&& m.v) ||| (m.t &&& m.v) ||| (m.p &&& m.w) |||
      (m.q &&& m.w) ||| (m.u &&& m.w) ||| (m.t &&& m.w) ||| (m.v &&& m.w) ||| (m.p &&& m.x) |||
      (m.q &&& m.x) ||| (m.t &&& m.x) ||| (m.v &&& m.x) ||| (m.p &&& m.j) ||| (m.q &&& m.j) |||
      (m.t &&& m.j) ||| (m.v &&& m.j) ||| (m.w &&& m.j) ||| (m.p &&& m.k) ||| (m.u &&& m.k) |||
      (m.t &&& m.k) ||| (m.w &&& m.k) ||| (m.x &&& m.k) ||| (m.j &&& m.k),
     m.p ||| m.q ||| m.u ||| m.t ||| m.v ||| m.w ||| m.x ||| m.j ||| m.k,
     (m.p &&& m.q &&& m.t) ||| (m.p &&& m.u &&& m.t) ||| (m.q &&& m.u &&& m.t) ||| (m.p &&& m.t &&& m.v) |||
      (m.u &&& m.t &&& m.v) ||| (m.s &&& m.t &&& m.v) ||| (m.p &&& m.q &&& m.w) ||| (m.p &&& m.u &&& m.w) |||
      (m.q &&& m.u &&& m.w) ||| (m.p &&& m.s &&& m.w) ||| (m.q &&& m.s &&& m.w) ||| (m.p &&& m.t &&& m.w) |||
      (m.u &&& m.t &&& m.w) ||| (m.s &&& m.t &&& m.w) ||| (m.p &&& m.v &&& m.w) ||| (m.u &&& m.v &&& m.w) |||
      (m.s &&& m.v &&& m.w) ||| (m.p &&& m.q &&& m.x) ||| (m.u &&& m.x) ||| (m.p &&& m.s &&& m.x) |||
      (m.q &&& m.s &&& m.x) ||| (m.p &&& m.t &&& m.x) ||| (m.q &&& m.t &&& m.x) ||| (m.s &&& m.t &&& m.x) |||
      (m.p &&& m.v &&& m.x) ||| (m.s &&& m.v &&& m.x) ||| (m.t &&& m.v &&& m.x) ||| m.y |||
      (m.p &&& m.t &&& m.j) ||| (m.q &&& m.t &&& m.j) ||| (m.t &&& m.v &&& m.j) ||| (m.p &&& m.w &&& m.j) |||
      (m.q &&& m.w &&& m.j) ||| (m.t &&& m.w &&& m.j) ||| (m.v &&& m.w &&& m.j) ||| (m.x &&& m.j) |||
      (m.q &&& m.k) ||| (m.p &&& m.u &&& m.k) ||| (m.v &&& m.k) ||| (m.p &&& m.w &&& m.k) |||
      (m.u &&& m.w &&& m.k) ||| (m.s &&& m.w &&& m.k) ||| (m.p &&& m.x &&& m.k) ||| (m.s &&& m.x &&& m.k) |||
      (m.p &&& m.j &&& m.k) ||| (m.w &&& m.j &&& m.k)⟩

def input (s : Mask) : Input Bool :=
  ⟨s.p,s.q,s.r,s.u,s.s,s.t,s.v,s.w,s.x,s.y,s.j,s.k⟩

def layer (mode : Mode) (h : Bool) (s : Mask) : Out :=
  let z := formula mode h (input s)
  ⟨z.a,z.b,z.c,z.d⟩

private theorem and_eq (a b : Bool) : (a &&& b) = (a && b) := rfl
private theorem or_eq (a b : Bool) : (a ||| b) = (a || b) := rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem read_formula (mode : Mode) (h : Bool) (s : Input Nat) (i : Nat) :
    read i (formula mode h s) = layer mode h (readMask i s) := by
  cases mode <;> cases h <;>
    simp only [formula,Packed.read,layer,input,readMask,Nat.testBit_and,Nat.testBit_or,and_eq,or_eq]

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

theorem layer_mono (mode : Mode) (flag : Bool) {s t : Mask} (h : le s t) :
    sub (layer mode flag s) (layer mode flag t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y,j,k⟩ := h
  cases mode <;> cases flag <;> simp only [sub,layer,formula,input,and_eq,or_eq] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

end RA.Spire
