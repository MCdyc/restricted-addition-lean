import RestrictedAddition.MirrorDefs

namespace RA.Mirror

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
The four capacities are 0, 3, 2, 1. -/
def layer (f : Side.Order) (z : Bool) (m : Mask) : Out :=
  match f, z with
  | .bcd, false =>
    ⟨m.u || (m.q && m.r && m.w) || (m.p && m.r && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.r && m.x) || (m.p && m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.r && m.y) || (m.p && m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.q && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.p && m.q && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.s || m.t || m.v || m.x,
     m.q || (m.p && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.s && m.v) ||
      (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     m.r || (m.p && m.q && m.t) || (m.p && m.s && m.t) || (m.q && m.s && m.t) || (m.q && m.v) ||
      (m.p && m.s && m.v) || (m.p && m.t && m.v) || (m.q && m.w) || (m.p && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .bcd, true =>
    ⟨m.u || (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.r && m.x) || (m.p && m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.r && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.q && m.t && m.y) || (m.r && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.q && m.v && m.y) ||
      (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.p && m.q && m.x && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     m.q || (m.p && m.r) || (m.p && m.s) || (m.r && m.s) || (m.p && m.t) || (m.s && m.t) ||
      (m.p && m.v) || (m.r && m.v) || (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) ||
      (m.s && m.x) || (m.v && m.x),
     (m.p && m.q && m.r) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.r && m.t) || (m.p && m.s && m.t) || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.q && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .bdc, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.r && m.v) || (m.r && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.p && m.q && m.t && m.x) || (m.q && m.r && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.q && m.r && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.p && m.q && m.x && m.y) || (m.p && m.r && m.x && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.r && m.s && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.s || m.t || m.v || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.s && m.v) ||
      (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.q && m.r) || (m.p && m.r && m.s) || (m.p && m.q && m.t) || (m.p && m.r && m.u && m.t) ||
      (m.p && m.s && m.t) || (m.q && m.s && m.t) || (m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.t && m.v) ||
      (m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) ||
      (m.p && m.s && m.x) || (m.r && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .bdc, true =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.r && m.v) || (m.r && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.p && m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.q && m.s && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.q && m.r && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) ||
      (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.p && m.q && m.x && m.y) ||
      (m.p && m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.r && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.q || m.s || m.t || m.v || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.s && m.v) ||
      (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.p && m.q && m.r) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.u && m.t) || (m.p && m.s && m.t) || (m.p && m.q && m.v) ||
      (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.r && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.t && m.v && m.w) || (m.p && m.q && m.x) || (m.p && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .cbd, false =>
    ⟨m.u || (m.p && m.q && m.r && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) || (m.r && m.x) ||
      (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.r && m.y) || (m.q && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.q && m.x && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.q || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.q && m.s) || (m.p && m.t) || (m.s && m.t) ||
      (m.p && m.v) || (m.q && m.v) || (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) ||
      (m.s && m.x) || (m.v && m.x),
     m.r || (m.q && m.s) || (m.q && m.t) || (m.p && m.s && m.t) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .cbd, true =>
    ⟨m.u || (m.p && m.r && m.w) || (m.p && m.q && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.x) ||
      (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.q && m.r && m.y) || (m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.r && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.q && m.x && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.r) || (m.p && m.s) || (m.q && m.s) || (m.r && m.s) ||
      (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.q && m.r) || (m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.t) || (m.r && m.t) ||
      (m.p && m.s && m.t) || (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) ||
      (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .cdb, false =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.q && m.r && m.y) || (m.q && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) || (m.p && m.r && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.q && m.v && m.w && m.y) || (m.r && m.v && m.w && m.y) || (m.q && m.x && m.y) ||
      (m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.r) || (m.p && m.s) || (m.q && m.s) || (m.r && m.s) ||
      (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.q && m.r) || (m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.t) ||
      (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.p && m.t && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.r && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .cdb, true =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.q && m.r && m.y) || (m.q && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) || (m.p && m.r && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.q && m.v && m.w && m.y) || (m.r && m.v && m.w && m.y) || (m.q && m.x && m.y) ||
      (m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.r) || (m.p && m.s) || (m.q && m.s) || (m.r && m.s) ||
      (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.q && m.r) || (m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.t) ||
      (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.p && m.t && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.r && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .dbc, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.q && m.r && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.q && m.r && m.y) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.p && m.r && m.x && m.y) ||
      (m.q && m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.r && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y) ||
      (m.q && m.w && m.x && m.y),
     m.p || m.q || m.s || m.t || m.v || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.s && m.v) ||
      (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.p && m.q && m.r) || (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.p && m.q && m.t) ||
      (m.p && m.r && m.u && m.t) || (m.p && m.s && m.t) || (m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.r && m.x) || (m.q && m.r && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.t && m.x) ||
      (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || m.y⟩
  | .dbc, true =>
    ⟨m.u || (m.p && m.r && m.t) || (m.q && m.r && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.q && m.r && m.y) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.p && m.r && m.x && m.y) ||
      (m.q && m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.r && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y) ||
      (m.q && m.w && m.x && m.y),
     m.p || m.q || m.s || m.t || m.v || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.s && m.v) ||
      (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.p && m.q && m.r) || (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.p && m.q && m.t) ||
      (m.p && m.r && m.u && m.t) || (m.p && m.s && m.t) || (m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.r && m.x) || (m.q && m.r && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.t && m.x) ||
      (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || m.y⟩
  | .dcb, false =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.q && m.s && m.t) || (m.q && m.s && m.v) ||
      (m.q && m.t && m.v) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.r && m.y) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.r && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.r && m.v && m.w && m.y) || (m.r && m.x && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y) || (m.q && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     m.q || (m.p && m.r) || (m.p && m.s) || (m.r && m.s) || (m.p && m.t) || (m.s && m.t) ||
      (m.p && m.v) || (m.r && m.v) || (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) ||
      (m.s && m.x) || (m.v && m.x),
     (m.p && m.q && m.r) || (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.p && m.q && m.t) ||
      (m.p && m.s && m.t) || (m.q && m.v) || (m.p && m.r && m.v) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.v && m.w) || (m.r && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.t && m.v && m.w) || (m.r && m.x) || (m.p && m.s && m.x) || (m.q && m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .dcb, true =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.q && m.s && m.t) || (m.q && m.s && m.v) ||
      (m.q && m.t && m.v) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.r && m.y) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.r && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.r && m.v && m.w && m.y) || (m.r && m.x && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y) || (m.q && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     m.q || (m.p && m.r) || (m.p && m.s) || (m.r && m.s) || (m.p && m.t) || (m.s && m.t) ||
      (m.p && m.v) || (m.r && m.v) || (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) ||
      (m.s && m.x) || (m.v && m.x),
     (m.p && m.q && m.r) || (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.p && m.q && m.t) ||
      (m.p && m.s && m.t) || (m.q && m.v) || (m.p && m.r && m.v) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.v && m.w) || (m.r && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.t && m.v && m.w) || (m.r && m.x) || (m.p && m.s && m.x) || (m.q && m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 7000000 in
theorem layer_mono (f : Side.Order) (z : Bool) {s t : Mask} (inc : le s t) :
    sub (layer f z s) (layer f z t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  cases f <;> cases z <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ (f : Side.Order) (z : Bool), ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f z m).a → 4 ≤ count (ban f z m)) ∧
    ((layer f z m).b → 1 ≤ count (ban f z m)) ∧
    ((layer f z m).c → 2 ≤ count (ban f z m)) ∧
    ((layer f z m).d → 3 ≤ count (ban f z m)) := by
  intro f z
  cases f <;> cases z <;> decide +kernel

theorem layer_cap (f : Side.Order) (z : Bool) (s : Mask) :
    ((layer f z s).a → 4 ≤ count (ban f z s)) ∧
    ((layer f z s).b → 1 ≤ count (ban f z s)) ∧
    ((layer f z s).c → 2 ≤ count (ban f z s)) ∧
    ((layer f z s).d → 3 ≤ count (ban f z s)) :=
  cap_all f z s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (f : Side.Order) (z : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f z m k) + newCost (layer f z (more f z m k)) k ≤ count (layer f z m)

/- Each branch checks all 16,384 combinations of region and label bits. -/
private theorem point_bcd0 : pointwise .bcd false := by
  unfold pointwise
  decide +kernel

private theorem point_bcd1 : pointwise .bcd true := by
  unfold pointwise
  decide +kernel

private theorem point_bdc0 : pointwise .bdc false := by
  unfold pointwise
  decide +kernel

private theorem point_bdc1 : pointwise .bdc true := by
  unfold pointwise
  decide +kernel

private theorem point_cbd0 : pointwise .cbd false := by
  unfold pointwise
  decide +kernel

private theorem point_cbd1 : pointwise .cbd true := by
  unfold pointwise
  decide +kernel

private theorem point_cdb0 : pointwise .cdb false := by
  unfold pointwise
  decide +kernel

private theorem point_cdb1 : pointwise .cdb true := by
  unfold pointwise
  decide +kernel

private theorem point_dbc0 : pointwise .dbc false := by
  unfold pointwise
  decide +kernel

private theorem point_dbc1 : pointwise .dbc true := by
  unfold pointwise
  decide +kernel

private theorem point_dcb0 : pointwise .dcb false := by
  unfold pointwise
  decide +kernel

private theorem point_dcb1 : pointwise .dcb true := by
  unfold pointwise
  decide +kernel

theorem layer_point (f : Side.Order) (z : Bool) (s : Mask) (k : Out) :
    count (parents f z s k) + newCost (layer f z (more f z s k)) k ≤ count (layer f z s) := by
  have all : pointwise f z := by
    cases f <;> cases z
    · exact point_bcd0
    · exact point_bcd1
    · exact point_bdc0
    · exact point_bdc1
    · exact point_cbd0
    · exact point_cbd1
    · exact point_cdb0
    · exact point_cdb1
    · exact point_dbc0
    · exact point_dbc1
    · exact point_dcb0
    · exact point_dcb1
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Mirror
