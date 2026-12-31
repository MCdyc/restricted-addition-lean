import RestrictedAddition.ApexDefs

namespace RA.Apex
open Side

def layer (f : Order) (cd db : Bool) (m : Mask) : Out :=
  match f, cd, db with
  | .bcd, false, false =>
    ⟨m.u || (m.p && m.q && m.r && m.t) || (m.p && m.r && m.s && m.t) || (m.q && m.r && m.s && m.t) ||
      (m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.q && m.r && m.w) || (m.p && m.r && m.s && m.w) || (m.p && m.r && m.t && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.r && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.r && m.y) || (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.v && m.y) || (m.q && m.v && m.y) || (m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.p && m.t && m.x && m.y) || (m.p && m.w && m.x && m.y),
     (m.p && m.q && m.r) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || m.t || (m.q && m.v) ||
      (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.w) ||
      (m.s && m.w) || (m.r && m.u && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) ||
      (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.r && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.p && m.q && m.y) || (m.p && m.s && m.y) || (m.q && m.s && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.s && m.v && m.y) || (m.v && m.w && m.y) || (m.p && m.x && m.y) ||
      (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .bcd, false, true =>
    ⟨m.u || (m.q && m.r && m.w) || (m.p && m.r && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) || (m.r && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.p && m.s && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.r && m.y) || (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.p && m.q && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.s || m.t || m.v || m.x,
     m.q || (m.p && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) || (m.s && m.v) ||
      (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     m.r || (m.p && m.q && m.t) || (m.p && m.s && m.t) || (m.q && m.s && m.t) || (m.q && m.v) ||
      (m.p && m.s && m.v) || (m.p && m.t && m.v) || (m.q && m.w) || (m.p && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .bcd, true, false =>
    ⟨m.u || (m.p && m.q && m.r && m.t) || (m.p && m.r && m.s && m.t) || (m.q && m.r && m.s && m.t) ||
      (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.q && m.r && m.w) || (m.p && m.r && m.s && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.r && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.r && m.y) || (m.p && m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     (m.p && m.q && m.r) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || m.t || (m.p && m.q && m.v) ||
      (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.w) || (m.s && m.w) || (m.q && m.x) || (m.p && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.r && m.v && m.x) || (m.s && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.p && m.q && m.y) || (m.p && m.s && m.y) || (m.q && m.s && m.y) || (m.p && m.v && m.y) ||
      (m.s && m.v && m.y) || (m.p && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .bdc, false, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.r && m.v) || (m.q && m.t && m.v) ||
      (m.p && m.s && m.t && m.v) || (m.r && m.w) || (m.q && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.q && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) ||
      (m.q && m.s && m.t && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) || (m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.r && m.t && m.x && m.y) || (m.p && m.w && m.x && m.y),
     (m.p && m.r) || (m.r && m.s) || m.t || (m.q && m.v) || (m.p && m.s && m.v) || (m.p && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.q && m.y) || (m.p && m.s && m.y) || (m.q && m.s && m.y) || (m.r && m.v && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.s && m.v && m.y) || (m.v && m.w && m.y) || (m.p && m.x && m.y) ||
      (m.r && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     m.q || (m.p && m.s) || (m.p && m.r && m.u && m.t) || (m.p && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .bdc, false, true =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.r && m.v) || (m.r && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.p && m.q && m.t && m.x) ||
      (m.q && m.r && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.q && m.s && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.q && m.r && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.p && m.q && m.x && m.y) || (m.p && m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.r && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y),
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
  | .bdc, true, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.r && m.v) || (m.p && m.q && m.t && m.v) ||
      (m.p && m.s && m.t && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.w) || (m.q && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.p && m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.r && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y),
     (m.p && m.r) || (m.r && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.p && m.w) || (m.s && m.w) || (m.q && m.x) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.q && m.y) || (m.p && m.s && m.y) ||
      (m.q && m.s && m.y) || (m.p && m.v && m.y) || (m.s && m.v && m.y) || (m.p && m.x && m.y) ||
      (m.r && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     m.q || (m.p && m.s) || (m.p && m.r && m.u && m.t) || (m.p && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cbd, false, false =>
    ⟨m.u || (m.q && m.r && m.t) || (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) ||
      (m.p && m.r && m.t && m.v) || (m.p && m.s && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.q && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.x) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.q && m.y) || (m.r && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.p && m.w && m.x && m.y),
     (m.q && m.r) || (m.q && m.s) || (m.p && m.r && m.s) || m.t || (m.p && m.r && m.v) ||
      (m.p && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.w) || (m.s && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.u && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.r && m.v && m.x) || (m.s && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.q && m.u && m.y) || (m.p && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.s && m.v && m.y) ||
      (m.v && m.w && m.y) || (m.p && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cbd, false, true =>
    ⟨m.u || (m.p && m.q && m.r && m.w) || (m.p && m.q && m.s && m.w) || (m.p && m.r && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) || (m.p && m.r && m.v && m.w) ||
      (m.q && m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) ||
      (m.r && m.t && m.v && m.w) || (m.r && m.x) || (m.q && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.r && m.y) || (m.q && m.s && m.y) ||
      (m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.q && m.x && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.q || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.q && m.s) || (m.p && m.t) || (m.s && m.t) || (m.p && m.v) ||
      (m.q && m.v) || (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) || (m.s && m.x) ||
      (m.v && m.x),
     m.r || (m.q && m.s) || (m.q && m.t) || (m.p && m.s && m.t) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .cbd, true, false =>
    ⟨m.u || (m.q && m.r && m.t) || (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) ||
      (m.p && m.r && m.t && m.v) || (m.p && m.s && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.q && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.x) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.r && m.y) || (m.q && m.s && m.y) ||
      (m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.x && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     (m.q && m.r) || (m.q && m.s) || (m.p && m.r && m.s) || m.t || (m.p && m.r && m.v) ||
      (m.p && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.w) || (m.s && m.w) || (m.q && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.r && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.r && m.v && m.x) || (m.s && m.v && m.x) || (m.r && m.w && m.x) || (m.q && m.y) ||
      (m.p && m.s && m.y) || (m.p && m.v && m.y) || (m.s && m.v && m.y) || (m.p && m.x && m.y) ||
      (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cdb, false, false =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.p && m.q && m.s && m.t) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.q && m.t && m.v && m.w) || (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.q && m.y) || (m.p && m.s && m.t && m.y) || (m.p && m.v && m.y) ||
      (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.r && m.v && m.w && m.y) || (m.p && m.r && m.x && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.r && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y) || (m.r && m.w && m.x && m.y),
     m.r || (m.q && m.s) || m.t || (m.p && m.s && m.v) || (m.p && m.w) || (m.s && m.w) ||
      (m.q && m.v && m.w) || (m.q && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.q && m.u && m.y) || (m.p && m.s && m.y) || (m.p && m.u && m.v && m.y) ||
      (m.s && m.v && m.y) || (m.v && m.w && m.y) || (m.p && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.r && m.w) || (m.p && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cdb, false, true =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.p && m.q && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.q && m.t && m.v && m.w) || (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.q && m.r && m.y) || (m.q && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) || (m.p && m.r && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.q && m.v && m.w && m.y) || (m.r && m.v && m.w && m.y) || (m.q && m.x && m.y) || (m.r && m.x && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.r) || (m.p && m.s) || (m.q && m.s) || (m.r && m.s) || (m.p && m.t) ||
      (m.s && m.t) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) || (m.s && m.v) || (m.t && m.v) ||
      m.w || (m.p && m.x) || (m.s && m.x) || (m.v && m.x),
     (m.q && m.r) || (m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.t) ||
      (m.p && m.r && m.v) || (m.p && m.s && m.v) || (m.p && m.t && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.s && m.v && m.w) || (m.t && m.v && m.w) ||
      (m.q && m.x) || (m.r && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | .cdb, true, false =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.p && m.q && m.s && m.t) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.q && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.q && m.t && m.v && m.w) || (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.q && m.r && m.y) || (m.q && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.q && m.x && m.y) || (m.p && m.r && m.x && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.r && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y) ||
      (m.r && m.w && m.x && m.y),
     m.r || (m.q && m.s) || m.t || (m.p && m.s && m.v) || (m.p && m.w) || (m.s && m.w) ||
      (m.q && m.v && m.w) || (m.q && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.q && m.y) || (m.p && m.s && m.y) || (m.p && m.v && m.y) ||
      (m.s && m.v && m.y) || (m.p && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.r && m.w) || (m.p && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dbc, false, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.q && m.r && m.t) || (m.q && m.s && m.t) || (m.r && m.s && m.t) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.p && m.q && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.r && m.t && m.x && m.y) ||
      (m.p && m.w && m.x && m.y) || (m.q && m.w && m.x && m.y),
     (m.p && m.r) || (m.q && m.r) || (m.q && m.s) || (m.r && m.s) || m.t || (m.q && m.v) ||
      (m.p && m.s && m.v) || (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.q && m.y) || (m.p && m.s && m.y) ||
      (m.r && m.v && m.y) || (m.p && m.u && m.v && m.y) || (m.s && m.v && m.y) || (m.v && m.w && m.y) ||
      (m.p && m.x && m.y) || (m.q && m.x && m.y) || (m.r && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.r && m.u && m.t) || (m.p && m.v) || (m.q && m.v) ||
      (m.r && m.v) || (m.s && m.v) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) ||
      (m.q && m.x) || (m.r && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dbc, false, true =>
    ⟨m.u || (m.p && m.r && m.t) || (m.q && m.r && m.t) || (m.q && m.s && m.t) || (m.r && m.s && m.t) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.r && m.w) || (m.q && m.s && m.w) ||
      (m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.r && m.y) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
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
  | .dbc, true, false =>
    ⟨m.u || (m.p && m.r && m.t) || (m.q && m.r && m.t) || (m.q && m.s && m.t) || (m.r && m.s && m.t) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.q && m.t && m.y) || (m.p && m.s && m.t && m.y) || (m.p && m.q && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.q && m.t && m.x && m.y) || (m.r && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.q && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y) || (m.q && m.w && m.x && m.y),
     (m.p && m.r) || (m.q && m.r) || (m.q && m.s) || (m.r && m.s) || m.t || (m.q && m.v) ||
      (m.p && m.s && m.v) || (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.q && m.y) || (m.p && m.s && m.y) ||
      (m.p && m.v && m.y) || (m.s && m.v && m.y) || (m.p && m.x && m.y) || (m.q && m.x && m.y) ||
      (m.r && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.r && m.u && m.t) || (m.p && m.v) || (m.q && m.v) ||
      (m.r && m.v) || (m.s && m.v) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) ||
      (m.q && m.x) || (m.r && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dcb, false, false =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.q && m.s && m.t) || (m.q && m.s && m.v) ||
      (m.q && m.t && m.v) || (m.p && m.s && m.t && m.v) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.r && m.y) || (m.p && m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.r && m.v && m.w && m.y) || (m.p && m.r && m.x && m.y) || (m.q && m.r && m.x && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.r && m.v && m.x && m.y) ||
      (m.p && m.w && m.x && m.y) || (m.q && m.w && m.x && m.y) || (m.r && m.w && m.x && m.y),
     m.r || (m.q && m.s) || m.t || (m.q && m.v) || (m.p && m.s && m.v) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.q && m.y) || (m.p && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.s && m.v && m.y) ||
      (m.v && m.w && m.y) || (m.p && m.x && m.y) || (m.q && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) || (m.p && m.r && m.w) ||
      (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dcb, false, true =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.q && m.s && m.t) || (m.q && m.s && m.v) ||
      (m.q && m.t && m.v) || (m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.q && m.r && m.y) || (m.p && m.q && m.s && m.y) || (m.p && m.s && m.t && m.y) ||
      (m.q && m.v && m.y) || (m.p && m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.q && m.w && m.y) || (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.r && m.v && m.w && m.y) ||
      (m.r && m.x && m.y) || (m.p && m.s && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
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
  | .dcb, true, false =>
    ⟨m.u || (m.r && m.s) || (m.r && m.t) || (m.q && m.s && m.t) || (m.q && m.s && m.v) ||
      (m.q && m.t && m.v) || (m.p && m.s && m.t && m.v) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.p && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.q && m.r && m.y) || (m.p && m.q && m.t && m.y) ||
      (m.p && m.s && m.t && m.y) || (m.p && m.q && m.v && m.y) || (m.p && m.r && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.q && m.w && m.y) ||
      (m.p && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.p && m.r && m.x && m.y) || (m.q && m.r && m.x && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.q && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.q && m.v && m.x && m.y) ||
      (m.r && m.v && m.x && m.y) || (m.p && m.w && m.x && m.y) || (m.q && m.w && m.x && m.y) ||
      (m.r && m.w && m.x && m.y),
     m.r || (m.q && m.s) || m.t || (m.q && m.v) || (m.p && m.s && m.v) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.q && m.y) || (m.p && m.s && m.y) || (m.p && m.v && m.y) || (m.s && m.v && m.y) ||
      (m.p && m.x && m.y) || (m.q && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) || (m.p && m.r && m.w) ||
      (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | _, true, true => ⟨false,false,false,false⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 10000000 in
theorem layer_mono (f : Order) (cd db : Bool) {s t : Mask} (inc : le s t) :
    sub (layer f cd db s) (layer f cd db t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  cases f <;> cases cd <;> cases db <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption | exact id

def pointwise (f : Order) (cd db : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f cd db m k) + newCost (layer f cd db (more f cd db m k)) k ≤
      count (layer f cd db m)

end RA.Apex
