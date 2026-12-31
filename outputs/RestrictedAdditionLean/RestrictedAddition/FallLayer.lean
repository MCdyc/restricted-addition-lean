import RestrictedAddition.FallDefs

namespace RA.Fall

/-- Four monotone layers in row order A, B, C, D. The virtual transfer to D
    targets the earlier cone X when z is true and the later cone Y otherwise. -/
def layer (f : Side.Order) (z : Bool) (m : Mask) : Out :=
  match f, z with
  | .bcd, false =>
    ⟨m.u || (m.p && m.r && m.x) || (m.q && m.r && m.x) || (m.r && m.s && m.x) ||
      (m.r && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.q && m.t && m.w && m.x) || (m.r && m.y) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.p && m.w && m.y) || (m.q && m.w && m.y),
     (m.p && m.r && m.s) || (m.q && m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.s && m.w) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.s && m.y) || (m.q && m.s && m.y) || (m.s && m.v && m.y) ||
      (m.p && m.x && m.y) || (m.q && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     m.r || (m.p && m.s) || (m.q && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .bcd, true =>
    ⟨m.u || (m.r && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.r && m.s && m.y) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.r && m.v && m.y) || (m.p && m.w && m.y) ||
      (m.q && m.w && m.y) || (m.r && m.w && m.y),
     (m.p && m.r && m.s) || (m.q && m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.s && m.w) || (m.p && m.q && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.p && m.s && m.y) ||
      (m.q && m.s && m.y) || (m.s && m.v && m.y) || (m.p && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.s) || (m.q && m.s) || (m.r && m.s) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.p && m.w) || (m.q && m.w) || (m.r && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.q && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .bdc, false =>
    ⟨m.u || (m.r && m.w) || (m.q && m.v && m.x) || (m.r && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.r && m.v && m.y) || (m.p && m.w && m.y) ||
      (m.q && m.w && m.y),
     (m.r && m.s) || m.t || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.s && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.p && m.s && m.y) || (m.q && m.s && m.y) ||
      (m.s && m.v && m.y) || (m.p && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.r) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) || (m.p && m.v) || (m.q && m.v) ||
      (m.r && m.v) || (m.s && m.v) || (m.p && m.w) || (m.q && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.q && m.x) || (m.r && m.x) || (m.s && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩
  | .bdc, true =>
    ⟨m.u || (m.r && m.w) || (m.q && m.v && m.x) || (m.r && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.r && m.v && m.y) || (m.p && m.w && m.y) ||
      (m.q && m.w && m.y),
     (m.r && m.s) || m.t || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.s && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.p && m.s && m.y) || (m.q && m.s && m.y) ||
      (m.s && m.v && m.y) || (m.p && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.r) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) || (m.p && m.v) || (m.q && m.v) ||
      (m.r && m.v) || (m.s && m.v) || (m.p && m.w) || (m.q && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.q && m.x) || (m.r && m.x) || (m.s && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩
  | .cbd, false =>
    ⟨m.u || (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.r && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.q && m.t && m.w && m.x) ||
      (m.r && m.t && m.w && m.x) || (m.q && m.y) || (m.r && m.y) || (m.p && m.v && m.y) ||
      (m.p && m.w && m.y),
     (m.p && m.q && m.s) || (m.p && m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.s && m.w) || (m.p && m.q && m.x) ||
      (m.p && m.r && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.q && m.v && m.x) || (m.r && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.q && m.w && m.x) || (m.r && m.w && m.x) ||
      (m.p && m.s && m.y) || (m.s && m.v && m.y) || (m.p && m.x && m.y) ||
      (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cbd, true =>
    ⟨m.u || (m.r && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.r && m.s && m.y) ||
      (m.q && m.s && m.t && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.r && m.v && m.y) || (m.p && m.w && m.y) || (m.q && m.w && m.y) ||
      (m.r && m.w && m.y),
     (m.p && m.r && m.s) || (m.q && m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.s && m.w) || (m.q && m.x) ||
      (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.p && m.s && m.y) || (m.q && m.s && m.y) ||
      (m.s && m.v && m.y) || (m.p && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.s) || (m.q && m.s) || (m.r && m.s) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.p && m.w) || (m.q && m.w) || (m.r && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cdb, false =>
    ⟨m.u || (m.r && m.t) || (m.r && m.s && m.w) || (m.q && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.q && m.t && m.w && m.x) ||
      (m.q && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     m.r || m.t || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.p && m.w) || (m.s && m.w) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.q && m.v && m.x) || (m.s && m.v && m.x) || (m.q && m.w && m.x) || (m.q && m.y) ||
      (m.p && m.s && m.y) || (m.p && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.r && m.w) ||
      (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩
  | .cdb, true =>
    ⟨m.u || (m.r && m.t) || (m.r && m.s && m.w) || (m.q && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.q && m.s && m.v && m.y) || (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.q && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y),
     m.r || m.t || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.s && m.y) || (m.q && m.s && m.y) ||
      (m.p && m.v && m.y) || (m.q && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     (m.p && m.s) || (m.q && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) ||
      (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩
  | .dbc, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.q && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     (m.p && m.r) || (m.q && m.r) || (m.q && m.s) || (m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.s && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.s && m.v && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) || (m.s && m.v) ||
      (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dbc, true =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.q && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     (m.p && m.r) || (m.q && m.r) || (m.q && m.s) || (m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.s && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.s && m.v && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) || (m.s && m.v) ||
      (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dcb, false =>
    ⟨m.u || (m.r && m.t) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     m.r || (m.q && m.s) || m.t || (m.p && m.s && m.v) || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.s && m.y) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) ||
      (m.p && m.r && m.w) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) ||
      (m.q && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dcb, true =>
    ⟨m.u || (m.r && m.t) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     m.r || (m.q && m.s) || m.t || (m.p && m.s && m.v) || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.s && m.y) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) ||
      (m.p && m.r && m.w) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) ||
      (m.q && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 8000000 in
theorem layer_mono (f : Side.Order) (z : Bool) {s t : Mask} (h : le s t) :
    sub (layer f z s) (layer f z t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := h
  cases f <;> cases z <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ (f : Side.Order) (z : Bool), ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f z m).a → 4 ≤ count (ban f z m)) ∧
    ((layer f z m).b → 3 ≤ count (ban f z m)) ∧
    ((layer f z m).c → 1 ≤ count (ban f z m)) ∧
    ((layer f z m).d → 2 ≤ count (ban f z m)) := by
  intro f z
  cases f <;> cases z <;> decide +kernel

theorem layer_cap (f : Side.Order) (z : Bool) (s : Mask) :
    ((layer f z s).a → 4 ≤ count (ban f z s)) ∧
    ((layer f z s).b → 3 ≤ count (ban f z s)) ∧
    ((layer f z s).c → 1 ≤ count (ban f z s)) ∧
    ((layer f z s).d → 2 ≤ count (ban f z s)) :=
  cap_all f z s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

def pointwise (f : Side.Order) (z : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f z m k) + newCost (layer f z (more f z m k)) k ≤ count (layer f z m)

end RA.Fall
