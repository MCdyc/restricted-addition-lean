import RestrictedAddition.RelayDefs

namespace RA.Relay

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
The four capacities are 0, 2, 3, 1. -/
def layer (f g h z : Bool) (m : Mask) : Out :=
  match f, g, h, z with
  | false, false, false, false =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.s && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.t && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || m.x,
     m.p || m.u || (m.q && m.s) || (m.s && m.t) || m.v || m.w || (m.s && m.x),
     (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.u && m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.u && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) ||
      (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || m.y⟩
  | false, false, false, true =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.s && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.t && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || (m.u && m.x) || (m.v && m.x),
     m.p || m.u || (m.q && m.s) || (m.s && m.t) || m.v || m.w || m.x,
     (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.u && m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.u && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.u && m.x) ||
      (m.q && m.s && m.x) || (m.u && m.t && m.x) || (m.s && m.t && m.x) || (m.q && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.t && m.v && m.x) || m.y⟩
  | false, false, true, false =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.s && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.t && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.p && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.q && m.u && m.v && m.x) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.w && m.x),
     m.p || m.u || (m.q && m.s) || (m.s && m.t) || m.v || m.w || m.x,
     (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.u && m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.u && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.u && m.x) || (m.q && m.u && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.u && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.v && m.x) || m.y⟩
  | false, false, true, true =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.s && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.t && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.p && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.q && m.u && m.v && m.x) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.w && m.x),
     m.p || m.u || (m.q && m.s) || (m.s && m.t) || m.v || m.w || m.x,
     (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.u && m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.u && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.u && m.x) || (m.q && m.u && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.u && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.v && m.x) || m.y⟩
  | false, true, false, false =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.t && m.v) || (m.p && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.q && m.s && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.q && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.y) ||
      (m.p && m.u && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.s && m.w && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || m.x,
     m.p || m.u || m.v || m.w,
     (m.q && m.s) || (m.p && m.u && m.s) || (m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.u && m.x) || (m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.p && m.w && m.x) || m.y⟩
  | false, true, false, true =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.t && m.v) || (m.p && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.p && m.u && m.s && m.x) ||
      (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.q && m.s && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.q && m.s && m.y) ||
      (m.p && m.u && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.s && m.w && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || (m.u && m.x) || (m.v && m.x),
     m.p || m.u || m.v || m.w || m.x,
     (m.q && m.s) || (m.p && m.u && m.s) || (m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.p && m.x) || (m.q && m.u && m.x) || (m.u && m.t && m.x) || (m.q && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.t && m.v && m.x) || m.y⟩
  | false, true, true, false =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.t && m.v) || (m.p && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.p && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.q && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.q && m.s && m.y) || (m.p && m.u && m.s && m.y) || (m.p && m.u && m.v && m.y) ||
      (m.q && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.s && m.x && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.w && m.x),
     m.p || m.u || m.v || m.w || m.x,
     (m.q && m.s) || (m.p && m.u && m.s) || (m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.s && m.x) || (m.u && m.t && m.x) ||
      (m.v && m.x) || m.y⟩
  | false, true, true, true =>
    ⟨m.r || (m.q && m.t) || (m.p && m.u && m.t) || (m.p && m.t && m.v) || (m.p && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.p && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.q && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.q && m.s && m.y) || (m.p && m.u && m.s && m.y) || (m.p && m.u && m.v && m.y) ||
      (m.q && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.s && m.x && m.y),
     m.q || (m.p && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.w && m.x),
     m.p || m.u || m.v || m.w || m.x,
     (m.q && m.s) || (m.p && m.u && m.s) || (m.s && m.t) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.s && m.x) || (m.u && m.t && m.x) ||
      (m.v && m.x) || m.y⟩
  | true, false, false, _ =>
    ⟨m.r || (m.p && m.u && m.t) || (m.q && m.u && m.t) || (m.q && m.v) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.u && m.v && m.y) || (m.p && m.q && m.w && m.y),
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.u && m.w) || (m.v && m.w) || (m.q && m.x) ||
      (m.u && m.x) || (m.v && m.x),
     m.p || m.q || m.u || m.v || m.w || m.x,
     (m.p && m.q && m.u) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.u && m.v) ||
      (m.u && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) ||
      (m.q && m.u && m.x) || (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.t && m.v && m.x) || m.y⟩
  | true, false, true, _ =>
    ⟨m.r || (m.p && m.u && m.t) || (m.q && m.u && m.t) || (m.q && m.v) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.p && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.u && m.v && m.y),
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.u && m.w) || (m.v && m.w) || (m.p && m.x) ||
      (m.u && m.x) || (m.w && m.x),
     m.p || m.q || m.u || m.v || m.w || m.x,
     (m.p && m.q && m.u) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.u && m.v) ||
      (m.u && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.v && m.x) || m.y⟩
  | true, true, false, _ =>
    ⟨m.r || (m.p && m.q && m.s) || (m.p && m.q && m.t) || (m.q && m.v) || (m.p && m.t && m.v) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y),
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.u && m.w) || (m.v && m.w) || (m.q && m.x) ||
      (m.u && m.x) || (m.v && m.x),
     m.p || m.q || m.u || m.v || m.w || m.x,
     (m.p && m.q && m.u) || (m.p && m.u && m.t) || (m.q && m.u && m.t) || (m.s && m.t) ||
      (m.p && m.u && m.v) || (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.u && m.w) || (m.q && m.u && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.u && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.t && m.v && m.x) || m.y⟩
  | true, true, true, _ =>
    ⟨m.r || (m.p && m.q && m.s) || (m.p && m.q && m.t) || (m.q && m.v) || (m.p && m.t && m.v) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.p && m.s && m.x) || (m.p && m.t && m.x) ||
      (m.p && m.u && m.v && m.x) || (m.p && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y),
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || m.s || m.t || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.u && m.w) || (m.v && m.w) || (m.p && m.x) ||
      (m.u && m.x) || (m.w && m.x),
     m.p || m.q || m.u || m.v || m.w || m.x,
     (m.p && m.q && m.u) || (m.p && m.u && m.t) || (m.q && m.u && m.t) || (m.s && m.t) ||
      (m.p && m.u && m.v) || (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.u && m.w) || (m.q && m.u && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) ||
      (m.v && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 4000000 in
theorem layer_mono (f g h z : Bool) {s t : Mask} (inc : le s t) :
    sub (layer f g h z s) (layer f g h z t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  cases f <;> cases g <;> cases h <;> cases z <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ f g h z p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f g h z m).a → 4 ≤ count (ban f g h z m)) ∧
    ((layer f g h z m).b → 2 ≤ count (ban f g h z m)) ∧
    ((layer f g h z m).c → 1 ≤ count (ban f g h z m)) ∧
    ((layer f g h z m).d → 3 ≤ count (ban f g h z m)) := by
  decide +kernel

theorem layer_cap (f g h z : Bool) (s : Mask) :
    ((layer f g h z s).a → 4 ≤ count (ban f g h z s)) ∧
    ((layer f g h z s).b → 2 ≤ count (ban f g h z s)) ∧
    ((layer f g h z s).c → 1 ≤ count (ban f g h z s)) ∧
    ((layer f g h z s).d → 3 ≤ count (ban f g h z s)) :=
  cap_all f g h z s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (f g h z : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f g h z m k) + newCost (layer f g h z (more f g h z m k)) k ≤ count (layer f g h z m)

/- Each branch checks all 16,384 combinations of region and label bits. -/
private theorem point0000 : pointwise false false false false := by
  unfold pointwise
  decide +kernel

private theorem point0001 : pointwise false false false true := by
  unfold pointwise
  decide +kernel

private theorem point0010 : pointwise false false true false := by
  unfold pointwise
  decide +kernel

private theorem point0011 : pointwise false false true true := by
  unfold pointwise
  decide +kernel

private theorem point0100 : pointwise false true false false := by
  unfold pointwise
  decide +kernel

private theorem point0101 : pointwise false true false true := by
  unfold pointwise
  decide +kernel

private theorem point0110 : pointwise false true true false := by
  unfold pointwise
  decide +kernel

private theorem point0111 : pointwise false true true true := by
  unfold pointwise
  decide +kernel

private theorem point1000 : pointwise true false false false := by
  unfold pointwise
  decide +kernel

private theorem point1010 : pointwise true false true false := by
  unfold pointwise
  decide +kernel

private theorem point1100 : pointwise true true false false := by
  unfold pointwise
  decide +kernel

private theorem point1110 : pointwise true true true false := by
  unfold pointwise
  decide +kernel

theorem layer_point (f g h z : Bool) (s : Mask) (k : Out) :
    count (parents f g h z s k) + newCost (layer f g h z (more f g h z s k)) k ≤ count (layer f g h z s) := by
  have all : pointwise f g h z := by
    cases f <;> cases g <;> cases h <;> cases z
    · exact point0000
    · exact point0001
    · exact point0010
    · exact point0011
    · exact point0100
    · exact point0101
    · exact point0110
    · exact point0111
    · exact point1000
    · exact point1000
    · exact point1010
    · exact point1010
    · exact point1100
    · exact point1100
    · exact point1110
    · exact point1110
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Relay
