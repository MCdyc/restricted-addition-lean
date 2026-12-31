import RestrictedAddition.ReflexDefs

namespace RA.Reflex

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
The four capacities are 1, 3, 2, 0. -/
def layer (f h : Bool) (j : Target) (m : Mask) : Out :=
  match f, h, j with
  | false, false, .p =>
    ⟨m.r || (m.q && m.u) || (m.q && m.s) || (m.p && m.u && m.s) || (m.p && m.u && m.t) ||
      (m.p && m.s && m.t) || (m.p && m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.q && m.t && m.v) || (m.u && m.t && m.v) || (m.s && m.t && m.v) ||
      (m.q && m.w) || (m.p && m.u && m.w) || (m.u && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.u && m.t && m.w) || (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.u && m.s && m.x) || (m.u && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.t && m.v && m.x) ||
      (m.u && m.w && m.x) || (m.t && m.w && m.x) || (m.v && m.w && m.x),
     m.p || m.q || m.u || m.s || m.t || m.w || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.u && m.t) || (m.s && m.t) || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.u && m.w) || (m.s && m.w) || (m.t && m.w) || (m.q && m.x) ||
      (m.u && m.x) || (m.s && m.x) || (m.t && m.x) || (m.w && m.x),
     (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.r && m.u && m.s && m.w) || (m.p && m.r && m.t && m.w) || (m.q && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) ||
      (m.r && m.s && m.t && m.w) || (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.u && m.x) ||
      (m.r && m.u && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.u && m.t && m.x) ||
      (m.r && m.s && m.t && m.x) || (m.q && m.r && m.v && m.x) || (m.r && m.u && m.v && m.x) ||
      (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) || (m.r && m.t && m.v && m.x) ||
      (m.r && m.u && m.w && m.x) || (m.r && m.t && m.w && m.x) || (m.q && m.v && m.w && m.x) ||
      (m.r && m.v && m.w && m.x) || m.y⟩
  | false, false, .q =>
    ⟨m.r || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || (m.p && m.u && m.t) ||
      (m.p && m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.q && m.t && m.v) ||
      (m.u && m.t && m.v) || (m.s && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.u && m.x) || (m.s && m.x) || (m.p && m.v && m.x) ||
      (m.t && m.v && m.x) || (m.w && m.x),
     m.p || m.q || m.u || m.s || m.t || m.w || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.r && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.u && m.t) || (m.s && m.t) || m.v || (m.p && m.w) ||
      (m.u && m.w) || (m.t && m.w) || (m.p && m.x) || (m.u && m.x) || (m.t && m.x),
     (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.r && m.u && m.x) ||
      (m.r && m.s && m.x) || (m.r && m.t && m.v && m.x) || (m.r && m.w && m.x) || m.y⟩
  | false, false, .r =>
    ⟨m.r || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || (m.p && m.u && m.t) ||
      (m.p && m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.q && m.t && m.v) ||
      (m.u && m.t && m.v) || (m.s && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || m.x,
     m.p || m.q || m.u || m.s || m.t || m.w,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.r && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.u && m.t) || (m.s && m.t) || m.v || (m.p && m.w) ||
      (m.u && m.w) || (m.t && m.w) || (m.p && m.s && m.x),
     (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.r && m.x) || m.y⟩
  | false, true, .p =>
    ⟨m.r || (m.q && m.u) || (m.q && m.s) || (m.p && m.u && m.s) || (m.p && m.u && m.t) ||
      (m.p && m.s && m.t) || (m.p && m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.q && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) ||
      (m.u && m.s && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.s && m.t && m.w) ||
      (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.q && m.x) ||
      (m.p && m.u && m.x) || (m.p && m.t && m.x) || (m.p && m.v && m.x) || (m.u && m.w && m.x) ||
      (m.t && m.w && m.x) || (m.v && m.w && m.x),
     m.p || m.q || m.u || m.s || m.t || m.w || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.u && m.t) || (m.s && m.t) || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.u && m.w) || (m.s && m.w) || (m.t && m.w) || (m.p && m.x) ||
      (m.u && m.x) || (m.t && m.x) || (m.w && m.x),
     (m.p && m.q && m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.r && m.u && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) || (m.p && m.r && m.v && m.w) ||
      (m.q && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.q && m.r && m.x) ||
      (m.q && m.u && m.x) || (m.p && m.r && m.u && m.x) || (m.s && m.x) ||
      (m.p && m.r && m.t && m.x) || (m.u && m.t && m.x) || (m.p && m.r && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.r && m.u && m.w && m.x) || (m.r && m.t && m.w && m.x) ||
      (m.r && m.v && m.w && m.x) || m.y⟩
  | false, true, .q =>
    ⟨m.r || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || (m.p && m.u && m.t) ||
      (m.p && m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.q && m.t && m.v) ||
      (m.u && m.t && m.v) || (m.s && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.t && m.v && m.x) || (m.w && m.x),
     m.p || m.q || m.u || m.s || m.t || m.w || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.r && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.u && m.t) || (m.s && m.t) || m.v || (m.p && m.w) ||
      (m.u && m.w) || (m.t && m.w) || (m.p && m.r && m.x) || (m.u && m.x) || (m.t && m.x),
     (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.q && m.r && m.x) || (m.u && m.x) || (m.s && m.x) ||
      (m.p && m.r && m.t && m.x) || (m.p && m.r && m.v && m.x) || (m.r && m.t && m.v && m.x) ||
      (m.r && m.w && m.x) || m.y⟩
  | false, true, .r =>
    ⟨m.r || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || (m.p && m.u && m.t) ||
      (m.p && m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.q && m.t && m.v) ||
      (m.u && m.t && m.v) || (m.s && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.t && m.v && m.x) || (m.w && m.x),
     m.p || m.q || m.u || m.s || m.t || m.w || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.r && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.u && m.t) || (m.s && m.t) || m.v || (m.p && m.w) ||
      (m.u && m.w) || (m.t && m.w) || (m.p && m.r && m.x) || (m.u && m.x) || (m.t && m.x),
     (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.q && m.r && m.x) || (m.u && m.x) || (m.s && m.x) ||
      (m.p && m.r && m.t && m.x) || (m.p && m.r && m.v && m.x) || (m.r && m.t && m.v && m.x) ||
      (m.r && m.w && m.x) || m.y⟩
  | true, false, .p =>
    ⟨m.r || (m.p && m.q && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.q && m.t) ||
      (m.p && m.u && m.t) || (m.p && m.s && m.t) || (m.q && m.v) || (m.p && m.u && m.v) ||
      (m.p && m.s && m.v) || (m.p && m.t && m.v) || (m.u && m.t && m.v) || (m.s && m.t && m.v) ||
      (m.q && m.w) || (m.p && m.u && m.w) || (m.u && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.u && m.t && m.w) || (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.q && m.s && m.x) || (m.u && m.s && m.x) || (m.u && m.t && m.x) ||
      (m.s && m.t && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.t && m.v && m.x) ||
      (m.u && m.w && m.x) || (m.t && m.w && m.x) || (m.v && m.w && m.x),
     m.p || m.u || m.s || m.t || m.w || m.x,
     m.q || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.t) || (m.u && m.t) ||
      (m.s && m.t) || m.v || (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.t && m.w) ||
      (m.u && m.x) || (m.s && m.x) || (m.t && m.x) || (m.w && m.x),
     (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.r && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.r && m.u && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.p && m.x) ||
      (m.q && m.u && m.x) || (m.q && m.r && m.s && m.x) || (m.r && m.u && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.r && m.u && m.t && m.x) || (m.r && m.s && m.t && m.x) ||
      (m.r && m.u && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.r && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.r && m.u && m.w && m.x) ||
      (m.r && m.t && m.w && m.x) || (m.r && m.v && m.w && m.x) || m.y⟩
  | true, false, .q =>
    ⟨m.r || (m.p && m.s) || (m.q && m.u && m.s) || (m.q && m.t) || (m.p && m.u && m.t) ||
      (m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.u && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.u && m.s && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.s && m.t && m.w) ||
      (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.u && m.s && m.x) ||
      (m.t && m.x) || (m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x),
     m.p || m.u || m.s || m.t || m.w,
     m.q || (m.p && m.u) || (m.p && m.r && m.s) || (m.u && m.s) || (m.p && m.t) || (m.u && m.t) ||
      (m.s && m.t) || m.v || (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
     (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.r && m.u && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.r && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.p && m.r && m.v && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.r && m.u && m.s && m.x) || (m.r && m.t && m.x) || (m.r && m.v && m.x) ||
      (m.r && m.u && m.w && m.x) || m.y⟩
  | true, false, .r =>
    ⟨m.r || (m.p && m.s) || (m.q && m.u && m.s) || (m.q && m.t) || (m.p && m.u && m.t) ||
      (m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.u && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) || (m.s && m.w) ||
      (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      m.x,
     m.p || m.u || m.s || m.t || m.w,
     m.q || (m.p && m.u) || (m.p && m.r && m.s) || (m.u && m.s) || (m.p && m.t) || (m.u && m.t) ||
      (m.s && m.t) || m.v || (m.p && m.w) || (m.u && m.w) || (m.t && m.w) || (m.p && m.s && m.x),
     (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.r && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.r && m.x) || m.y⟩
  | true, true, .p =>
    ⟨m.r || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.u && m.t) ||
      (m.q && m.u && m.t) || (m.p && m.s && m.t) || (m.q && m.s && m.t) || (m.q && m.v) ||
      (m.p && m.u && m.v) || (m.p && m.s && m.v) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.u && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) || (m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.t && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.w && m.x) || (m.t && m.w && m.x) || (m.v && m.w && m.x),
     m.p || m.u || m.s || m.t || m.w || m.x,
     m.q || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.t) || (m.u && m.t) ||
      (m.s && m.t) || m.v || (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.t && m.w) ||
      (m.p && m.x) || (m.u && m.x) || (m.t && m.x) || (m.w && m.x),
     (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.s && m.x) || (m.u && m.t && m.x) || (m.u && m.v && m.x) ||
      m.y⟩
  | true, true, .q =>
    ⟨m.r || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.u && m.t) ||
      (m.q && m.u && m.t) || (m.p && m.s && m.t) || (m.q && m.s && m.t) || (m.q && m.v) ||
      (m.p && m.u && m.v) || (m.p && m.s && m.v) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.u && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) || (m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.t && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.w && m.x) || (m.t && m.w && m.x) || (m.v && m.w && m.x),
     m.p || m.u || m.s || m.t || m.w || m.x,
     m.q || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.t) || (m.u && m.t) ||
      (m.s && m.t) || m.v || (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.t && m.w) ||
      (m.p && m.x) || (m.u && m.x) || (m.t && m.x) || (m.w && m.x),
     (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.s && m.x) || (m.u && m.t && m.x) || (m.u && m.v && m.x) ||
      m.y⟩
  | true, true, .r =>
    ⟨m.r || (m.p && m.s) || (m.q && m.u && m.s) || (m.q && m.t) || (m.p && m.u && m.t) ||
      (m.q && m.v) || (m.p && m.u && m.v) || (m.p && m.t && m.v) || (m.u && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.q && m.w) || (m.p && m.u && m.w) || (m.s && m.w) ||
      (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.p && m.x) || (m.q && m.u && m.x) || (m.t && m.v && m.x) || (m.w && m.x),
     m.p || m.u || m.s || m.t || m.w || m.x,
     m.q || (m.p && m.u) || (m.p && m.r && m.s) || (m.u && m.s) || (m.p && m.t) || (m.u && m.t) ||
      (m.s && m.t) || m.v || (m.p && m.w) || (m.u && m.w) || (m.t && m.w) || (m.p && m.r && m.x) ||
      (m.u && m.x) || (m.t && m.x),
     (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.r && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.p && m.q && m.x) ||
      (m.u && m.x) || (m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.r && m.t && m.x) ||
      (m.p && m.r && m.v && m.x) || (m.r && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.r && m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 7000000 in
theorem layer_mono (f h : Bool) (j : Target) {s t : Mask} (inc : le s t) :
    sub (layer f h j s) (layer f h j t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  cases f <;> cases h <;> cases j <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ (f h : Bool) (j : Target), ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f h j m).a → 3 ≤ count (ban f h j m)) ∧
    ((layer f h j m).b → 1 ≤ count (ban f h j m)) ∧
    ((layer f h j m).c → 2 ≤ count (ban f h j m)) ∧
    ((layer f h j m).d → 4 ≤ count (ban f h j m)) := by
  intro f h j
  cases f <;> cases h <;> cases j <;> decide +kernel

theorem layer_cap (f h : Bool) (j : Target) (s : Mask) :
    ((layer f h j s).a → 3 ≤ count (ban f h j s)) ∧
    ((layer f h j s).b → 1 ≤ count (ban f h j s)) ∧
    ((layer f h j s).c → 2 ≤ count (ban f h j s)) ∧
    ((layer f h j s).d → 4 ≤ count (ban f h j s)) :=
  cap_all f h j s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (f h : Bool) (j : Target) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f h j m k) + newCost (layer f h j (more f h j m k)) k ≤ count (layer f h j m)

/- Each branch checks all 16,384 combinations of region and label bits. -/
private theorem point_t000 : pointwise false false .p := by
  unfold pointwise
  decide +kernel

private theorem point_t001 : pointwise false false .q := by
  unfold pointwise
  decide +kernel

private theorem point_t002 : pointwise false false .r := by
  unfold pointwise
  decide +kernel

private theorem point_t010 : pointwise false true .p := by
  unfold pointwise
  decide +kernel

private theorem point_t011 : pointwise false true .q := by
  unfold pointwise
  decide +kernel

private theorem point_t012 : pointwise false true .r := by
  unfold pointwise
  decide +kernel

private theorem point_t100 : pointwise true false .p := by
  unfold pointwise
  decide +kernel

private theorem point_t101 : pointwise true false .q := by
  unfold pointwise
  decide +kernel

private theorem point_t102 : pointwise true false .r := by
  unfold pointwise
  decide +kernel

private theorem point_t110 : pointwise true true .p := by
  unfold pointwise
  decide +kernel

private theorem point_t111 : pointwise true true .q := by
  unfold pointwise
  decide +kernel

private theorem point_t112 : pointwise true true .r := by
  unfold pointwise
  decide +kernel

theorem layer_point (f h : Bool) (j : Target) (s : Mask) (k : Out) :
    count (parents f h j s k) + newCost (layer f h j (more f h j s k)) k ≤ count (layer f h j s) := by
  have all : pointwise f h j := by
    cases f <;> cases h <;> cases j
    · exact point_t000
    · exact point_t001
    · exact point_t002
    · exact point_t010
    · exact point_t011
    · exact point_t012
    · exact point_t100
    · exact point_t101
    · exact point_t102
    · exact point_t110
    · exact point_t111
    · exact point_t112
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Reflex
