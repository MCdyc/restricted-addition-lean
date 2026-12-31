import RestrictedAddition.TailDefs

namespace RA.Tail

/-- Four increasing layer predicates for each order of the two
virtual and four physical transfers. -/
def layer (mode : Mode) (f : Bool) (m : Mask) : Out :=
  match mode, f with
  | .dagger true, true =>
    ⟨m.p || m.q || m.r || m.u || m.s || m.v || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || (m.p && m.s) ||
      (m.q && m.s) || (m.r && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.u && m.v) || (m.q && m.u && m.v) || (m.r && m.u && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.u && m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x),
     m.q || (m.p && m.r) || (m.p && m.u) || (m.r && m.u) || (m.p && m.s) || (m.u && m.s) ||
      (m.p && m.v) || (m.r && m.v) || (m.u && m.v) || (m.s && m.v) || m.w || (m.p && m.x) ||
      (m.u && m.x) || (m.v && m.x),
     (m.p && m.r && m.u && m.t) || (m.q && m.r && m.u && m.t) || (m.p && m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.p && m.s && m.w) || (m.q && m.u && m.s && m.w) ||
      (m.r && m.u && m.s && m.w) || (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.p && m.t && m.v && m.w) ||
      (m.r && m.x) || (m.p && m.q && m.s && m.x) || (m.p && m.u && m.s && m.x) ||
      (m.q && m.u && m.s && m.x) || (m.p && m.q && m.t && m.x) || (m.p && m.u && m.t && m.x) ||
      (m.q && m.u && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.p && m.t && m.w && m.x) || m.y⟩
  | .dagger false, true =>
    ⟨m.p || m.q || m.r || m.u || m.v || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || (m.p && m.s) ||
      (m.q && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.r && m.v) || (m.p && m.u && m.v) ||
      (m.q && m.u && m.v) || (m.r && m.u && m.v) || (m.s && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.p && m.q && m.x) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.u && m.w && m.x),
     m.q || (m.p && m.r) || (m.p && m.u) || (m.r && m.u) || m.s || (m.p && m.v) || (m.r && m.v) ||
      (m.u && m.v) || m.w || (m.p && m.x) || (m.u && m.x) || (m.v && m.x),
     (m.r && m.u && m.s) || (m.p && m.r && m.u && m.t) || (m.q && m.r && m.u && m.t) ||
      (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.q && m.t && m.v) ||
      (m.p && m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) ||
      (m.r && m.u && m.t && m.v) || (m.p && m.u && m.s && m.w) || (m.q && m.u && m.s && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.r && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.p && m.u && m.t && m.x) || (m.q && m.u && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.w && m.x) || (m.p && m.u && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || m.y⟩
  | .dagger true, false =>
    ⟨m.p || m.q || m.r || m.u || m.s || m.v || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || (m.p && m.r && m.v) || (m.p && m.u && m.v) || (m.r && m.u && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.u && m.s && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) || (m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x),
     (m.p && m.q) || (m.p && m.r) || (m.p && m.u) || (m.q && m.u) || (m.r && m.u) ||
      (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.u && m.v) || (m.s && m.v) || m.w || (m.p && m.x) || (m.u && m.x) || (m.v && m.x),
     (m.p && m.q && m.u && m.t) || (m.p && m.r && m.u && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.r && m.u && m.s && m.w) || (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.x) ||
      (m.q && m.u && m.x) || (m.q && m.s && m.x) || (m.p && m.u && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.u && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .dagger false, false =>
    ⟨m.p || m.q || m.r || m.u || m.v || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || (m.p && m.s) || (m.q && m.s) || m.t ||
      (m.p && m.r && m.v) || (m.p && m.u && m.v) || (m.r && m.u && m.v) || (m.s && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.u && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.u && m.w && m.x),
     (m.p && m.q) || (m.p && m.r) || (m.p && m.u) || (m.q && m.u) || (m.r && m.u) || m.s ||
      (m.p && m.v) || (m.q && m.v) || (m.r && m.v) || (m.u && m.v) || m.w || (m.p && m.x) ||
      (m.u && m.x) || (m.v && m.x),
     (m.q && m.u && m.s) || (m.r && m.u && m.s) || (m.p && m.q && m.u && m.t) ||
      (m.p && m.r && m.u && m.t) || (m.p && m.u && m.s && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.q && m.u && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.p && m.u && m.s && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.x) ||
      (m.q && m.u && m.x) || (m.q && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.u && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow true true, true =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) ||
      (m.s && m.v) || (m.p && m.w) || (m.u && m.w) || (m.v && m.w) || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || (m.p && m.s) ||
      (m.q && m.s) || (m.r && m.u && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.u && m.v) || (m.q && m.u && m.v) || (m.r && m.u && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.u && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) ||
      (m.u && m.w && m.x),
     m.p || m.q || m.u || m.s || m.v || m.w,
     (m.p && m.r && m.u && m.t) || (m.q && m.r && m.u && m.t) || (m.p && m.q && m.s && m.t) ||
      (m.p && m.r && m.s && m.t) || (m.q && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) ||
      (m.q && m.u && m.s && m.t) || (m.r && m.u && m.s && m.t) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) || (m.q && m.r && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.p && m.r && m.s && m.w) ||
      (m.p && m.u && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.r && m.u && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) || (m.p && m.u && m.x) ||
      (m.p && m.s && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow true false, true =>
    ⟨m.q || m.r || (m.p && m.u) || m.s || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || (m.p && m.s) ||
      (m.q && m.s) || (m.r && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.u && m.v) || (m.q && m.u && m.v) || (m.r && m.u && m.v) || (m.p && m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.p && m.q && m.x) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.s && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x),
     m.p || m.q || m.u || m.v || m.w,
     (m.p && m.r && m.u && m.t) || (m.q && m.r && m.u && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.r && m.w) || (m.p && m.r && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow false true, true =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.v && m.w) || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || (m.p && m.s) ||
      (m.q && m.s) || (m.r && m.u && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.u && m.v) || (m.q && m.u && m.v) || (m.r && m.u && m.v) || (m.s && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.r && m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.u && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x) ||
      (m.s && m.w && m.x),
     m.p || m.q || m.u || m.s || m.v || m.w,
     (m.p && m.r && m.u && m.s) || (m.q && m.r && m.u && m.s) || (m.p && m.r && m.u && m.t) ||
      (m.q && m.r && m.u && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) ||
      (m.r && m.u && m.t && m.v) || (m.q && m.r && m.w) || (m.p && m.r && m.u && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.p && m.s && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow false false, true =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.v && m.w) || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || (m.p && m.s) ||
      (m.q && m.s) || (m.r && m.u && m.s) || m.t || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.p && m.u && m.v) || (m.q && m.u && m.v) || (m.r && m.u && m.v) || (m.s && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.r && m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.u && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x) ||
      (m.s && m.w && m.x),
     m.p || m.q || m.u || m.s || m.v || m.w,
     (m.p && m.r && m.u && m.s) || (m.q && m.r && m.u && m.s) || (m.p && m.r && m.u && m.t) ||
      (m.q && m.r && m.u && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) ||
      (m.r && m.u && m.t && m.v) || (m.q && m.r && m.w) || (m.p && m.r && m.u && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.p && m.s && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow true true, false =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) ||
      (m.s && m.v) || (m.p && m.w) || (m.u && m.w) || (m.v && m.w) || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.u && m.s) || m.t || (m.p && m.r && m.v) || (m.p && m.u && m.v) ||
      (m.r && m.u && m.v) || (m.r && m.s && m.v) || (m.q && m.w) || (m.p && m.r && m.w) ||
      (m.p && m.u && m.w) || (m.r && m.u && m.w) || (m.s && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) || (m.u && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) ||
      (m.u && m.w && m.x),
     m.p || m.u || m.s || m.v || m.w,
     (m.p && m.q && m.u && m.t) || (m.p && m.r && m.u && m.t) || (m.p && m.q && m.s && m.t) ||
      (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) ||
      (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.p && m.r && m.s && m.w) ||
      (m.p && m.u && m.s && m.w) || (m.r && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) ||
      (m.r && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow true false, false =>
    ⟨m.q || m.r || (m.p && m.u) || m.s || (m.p && m.v) || (m.u && m.v) || (m.p && m.w) ||
      (m.u && m.w) || (m.v && m.w) || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || (m.p && m.r && m.v) || (m.p && m.u && m.v) || (m.r && m.u && m.v) ||
      (m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.s && m.w) || (m.p && m.v && m.w) || (m.u && m.v && m.w) || (m.q && m.x) ||
      (m.p && m.u && m.x) || (m.s && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.u && m.w && m.x),
     m.p || m.u || m.v || m.w,
     (m.p && m.q && m.u && m.t) || (m.p && m.r && m.u && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.p && m.q && m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.r && m.u && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.x) ||
      (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.q && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.t && m.w && m.x) ||
      m.y⟩
  | .bow false true, false =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.v && m.w) || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.u && m.s) || m.t || (m.p && m.r && m.v) || (m.p && m.u && m.v) ||
      (m.r && m.u && m.v) || (m.s && m.v) || (m.q && m.w) || (m.p && m.r && m.w) ||
      (m.p && m.u && m.w) || (m.r && m.u && m.w) || (m.r && m.s && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) || (m.u && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x) ||
      (m.s && m.w && m.x),
     m.p || m.u || m.s || m.v || m.w,
     (m.q && m.u && m.s) || (m.p && m.r && m.u && m.s) || (m.p && m.q && m.u && m.t) ||
      (m.p && m.r && m.u && m.t) || (m.p && m.u && m.s && m.t) || (m.r && m.u && m.s && m.t) ||
      (m.p && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.r && m.s && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) ||
      (m.r && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .bow false false, false =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.s) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.v && m.w) || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.u && m.s) || m.t || (m.p && m.r && m.v) || (m.p && m.u && m.v) ||
      (m.r && m.u && m.v) || (m.s && m.v) || (m.q && m.w) || (m.p && m.r && m.w) ||
      (m.p && m.u && m.w) || (m.r && m.u && m.w) || (m.r && m.s && m.w) || (m.p && m.v && m.w) ||
      (m.u && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) || (m.u && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.w && m.x) || (m.u && m.w && m.x) ||
      (m.s && m.w && m.x),
     m.p || m.u || m.s || m.v || m.w,
     (m.q && m.u && m.s) || (m.p && m.r && m.u && m.s) || (m.p && m.q && m.u && m.t) ||
      (m.p && m.r && m.u && m.t) || (m.p && m.u && m.s && m.t) || (m.r && m.u && m.s && m.t) ||
      (m.p && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.p && m.u && m.t && m.v) ||
      (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.r && m.u && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.r && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) ||
      (m.r && m.s && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) ||
      (m.p && m.s && m.v && m.w) || (m.p && m.t && m.v && m.w) || (m.q && m.t && m.v && m.w) ||
      (m.r && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.t && m.w && m.x) || m.y⟩
  | .high, true =>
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
  | .high, false =>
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
  | .low, true =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.t) || (m.u && m.t) || (m.p && m.v) || (m.t && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.t && m.w) || (m.v && m.w) || m.x,
     (m.p && m.q && m.r) || (m.p && m.r && m.u) || (m.q && m.r && m.u) || m.s ||
      (m.p && m.q && m.t) || (m.p && m.r && m.t) || (m.p && m.u && m.t) || (m.q && m.u && m.t) ||
      (m.r && m.u && m.t) || (m.p && m.q && m.v) || (m.p && m.r && m.v) || (m.u && m.v) ||
      (m.p && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.p && m.u && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) || (m.p && m.v && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.u && m.x) || (m.q && m.u && m.x) || (m.p && m.t && m.x) ||
      (m.u && m.t && m.x) || (m.p && m.v && m.x) || (m.p && m.w && m.x) || (m.q && m.w && m.x) ||
      (m.t && m.w && m.x) || (m.v && m.w && m.x) || (m.q && m.r && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.r && m.t && m.w && m.y) || (m.q && m.v && m.w && m.y) ||
      (m.r && m.v && m.w && m.y),
     m.p || m.q || m.u || m.t || m.v || m.w,
     (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) ||
      (m.q && m.u && m.s && m.t) || (m.r && m.u && m.s && m.t) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) || (m.p && m.s && m.t && m.v) ||
      (m.q && m.r && m.w) || (m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.q && m.u && m.s && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.u && m.t && m.w) ||
      (m.p && m.s && m.t && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) || (m.r && m.x) ||
      (m.p && m.q && m.s && m.x) || (m.p && m.u && m.s && m.x) || (m.q && m.u && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.u && m.t && m.x) || (m.p && m.s && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.v && m.w && m.x) || m.y⟩
  | .low, false =>
    ⟨m.q || m.r || (m.p && m.u) || (m.p && m.t) || (m.u && m.t) || (m.p && m.v) || (m.t && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.t && m.w) || (m.v && m.w) || m.x,
     (m.q && m.r) || (m.q && m.u) || (m.p && m.r && m.u) || m.s || (m.p && m.r && m.t) ||
      (m.p && m.u && m.t) || (m.r && m.u && m.t) || (m.p && m.q && m.v) || (m.p && m.r && m.v) ||
      (m.u && m.v) || (m.p && m.t && m.v) || (m.q && m.t && m.v) || (m.q && m.w) ||
      (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.p && m.t && m.w) || (m.u && m.t && m.w) ||
      (m.p && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) || (m.p && m.t && m.x) ||
      (m.u && m.t && m.x) || (m.p && m.v && m.x) || (m.p && m.w && m.x) || (m.t && m.w && m.x) ||
      (m.v && m.w && m.x) || (m.r && m.t && m.w && m.y) || (m.r && m.v && m.w && m.y),
     m.p || m.u || m.t || m.v || m.w,
     (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) || (m.r && m.u && m.s && m.t) ||
      (m.r && m.t && m.v) || (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) ||
      (m.p && m.s && m.t && m.v) || (m.q && m.s && m.t && m.v) || (m.p && m.q && m.r && m.w) ||
      (m.q && m.u && m.w) || (m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.r && m.s && m.w) || (m.p && m.u && m.s && m.w) || (m.r && m.t && m.w) ||
      (m.p && m.u && m.t && m.w) || (m.p && m.s && m.t && m.w) || (m.q && m.s && m.t && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.u && m.v && m.w) || (m.p && m.s && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.q && m.x) || (m.r && m.x) || (m.p && m.u && m.s && m.x) ||
      (m.p && m.u && m.t && m.x) || (m.p && m.s && m.t && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.p && m.v && m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 9000000 in
theorem layer_mono (mode : Mode) (f : Bool) {s t : Mask} (h : le s t) :
    sub (layer mode f s) (layer mode f t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := h
  rcases mode with ⟨_|_⟩ | ⟨(_|_),(_|_)⟩ | _ | _ <;> cases f <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ (mode : Mode), ∀ f p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer mode f m).a → 4 - (caps mode).a ≤ count (ban mode f m)) ∧
    ((layer mode f m).b → 4 - (caps mode).b ≤ count (ban mode f m)) ∧
    ((layer mode f m).c → 4 - (caps mode).c ≤ count (ban mode f m)) ∧
    ((layer mode f m).d → 4 - (caps mode).d ≤ count (ban mode f m)) := by
  intro mode
  rcases mode with ⟨_|_⟩ | ⟨(_|_),(_|_)⟩ | _ | _ <;> decide +kernel

theorem layer_cap (mode : Mode) (f : Bool) (s : Mask) :
    ((layer mode f s).a → 4 - (caps mode).a ≤ count (ban mode f s)) ∧
    ((layer mode f s).b → 4 - (caps mode).b ≤ count (ban mode f s)) ∧
    ((layer mode f s).c → 4 - (caps mode).c ≤ count (ban mode f s)) ∧
    ((layer mode f s).d → 4 - (caps mode).d ≤ count (ban mode f s)) :=
  cap_all mode f s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

def pointwise (mode : Mode) (f : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents mode f m k) + newCost (layer mode f (more mode f m k)) k ≤ count (layer mode f m)

end RA.Tail
