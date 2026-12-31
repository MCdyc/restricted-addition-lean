import RestrictedAddition.BasinDefs

namespace RA.Basin

def formula0 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.p && m.q && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.p && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.r && m.s && m.t && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.r && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.r && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) ||
      (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.u && m.v && m.w && m.x) ||
      m.y⟩

def formula1 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.r && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.u && m.t && m.w) || (m.q && m.r && m.x) || (m.q && m.u && m.x) || (m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.u && m.s && m.x) || (m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.u && m.t && m.v && m.w) || (m.p && m.x) || (m.r && m.u && m.x) || (m.q && m.u && m.s && m.x) ||
      (m.q && m.u && m.t && m.x) || (m.u && m.s && m.t && m.x) || (m.q && m.r && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) || (m.u && m.s && m.v && m.x) || (m.t && m.v && m.x) ||
      (m.u && m.w && m.x) || (m.q && m.v && m.w && m.x) || (m.s && m.v && m.w && m.x) || m.y⟩

def formula2 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.r && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.u && m.t && m.w) || (m.q && m.r && m.x) || (m.q && m.u && m.x) || (m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.u && m.s && m.x) || (m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.u && m.t && m.v && m.w) || (m.p && m.x) || (m.r && m.u && m.x) || (m.q && m.u && m.s && m.x) ||
      (m.q && m.u && m.t && m.x) || (m.u && m.s && m.t && m.x) || (m.q && m.r && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) || (m.u && m.s && m.v && m.x) || (m.t && m.v && m.x) ||
      (m.u && m.w && m.x) || (m.q && m.v && m.w && m.x) || (m.s && m.v && m.w && m.x) || m.y⟩

def formula3 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.p && m.q && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.r && m.s && m.t && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) || (m.r && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.r && m.x && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.u && m.v && m.w && m.x) ||
      m.y⟩

def formula4 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.p && m.q && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.r && m.s && m.t && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) || (m.r && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.r && m.x && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.u && m.v && m.w && m.x) ||
      m.y⟩

def formula5 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.p && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula6 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.p && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula7 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.u) || (m.r && m.u) || (m.p && m.q && m.s) || (m.r && m.s) ||
      (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.t) || (m.q && m.t) ||
      (m.r && m.t) || (m.u && m.s && m.t) || m.v || (m.p && m.q && m.w) ||
      (m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.u && m.s && m.w) || (m.u && m.t && m.w) || (m.q && m.u && m.x) || (m.q && m.s && m.x) ||
      (m.u && m.s && m.x) || (m.t && m.x) || (m.q && m.w && m.x) || (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.q && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.u && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.p && m.q && m.v && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.u && m.t && m.v && m.w) || (m.p && m.x) ||
      (m.q && m.r && m.x) || (m.r && m.s && m.x) || (m.q && m.u && m.s && m.x) || (m.r && m.t && m.x) ||
      (m.q && m.u && m.t && m.x) || (m.u && m.s && m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.u && m.s && m.v && m.x) || (m.t && m.v && m.x) || (m.r && m.w && m.x) || (m.u && m.w && m.x) ||
      (m.q && m.v && m.w && m.x) || (m.s && m.v && m.w && m.x) || m.y⟩

def formula8 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.q && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula9 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.q && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula10 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.q && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula11 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.q && m.t && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula12 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.q && m.s && m.x) ||
      (m.p && m.q && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.s && m.t && m.w && m.x) || (m.p && m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.r && m.x && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.u && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.p && m.x) || (m.r && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.q && m.v && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula13 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.p && m.t) || (m.q && m.t) || (m.s && m.t) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.w && m.x),
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.q && m.t) || (m.r && m.t) || (m.p && m.u && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.t && m.w) || (m.q && m.r && m.x) || (m.q && m.u && m.x) || (m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.u && m.s && m.x) || (m.u && m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) ||
      (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.u && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.p && m.x) ||
      (m.r && m.u && m.x) || (m.q && m.u && m.s && m.x) || (m.q && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.q && m.r && m.v && m.x) || (m.q && m.u && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.u && m.s && m.v && m.x) || (m.u && m.t && m.v && m.x) || (m.u && m.w && m.x) || (m.q && m.v && m.w && m.x) ||
      (m.s && m.v && m.w && m.x) || m.y⟩

def formula14 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.p && m.t) || (m.q && m.t) || (m.s && m.t) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.w && m.x),
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.q && m.t) || (m.r && m.t) || (m.p && m.u && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.t && m.w) || (m.q && m.r && m.x) || (m.q && m.u && m.x) || (m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.u && m.s && m.x) || (m.u && m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) ||
      (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.u && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.p && m.x) ||
      (m.r && m.u && m.x) || (m.q && m.u && m.s && m.x) || (m.q && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.q && m.r && m.v && m.x) || (m.q && m.u && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.u && m.s && m.v && m.x) || (m.u && m.t && m.v && m.x) || (m.u && m.w && m.x) || (m.q && m.v && m.w && m.x) ||
      (m.s && m.v && m.w && m.x) || m.y⟩

def formula15 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.q && m.r && m.t) || (m.r && m.s && m.t) ||
      (m.p && m.q && m.v) || (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.q && m.s && m.t && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.p && m.q && m.t && m.x) || (m.q && m.s && m.t && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.s && m.t && m.w && m.x) || (m.p && m.v && m.w && m.x) ||
      (m.s && m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.r && m.t && m.v && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.r && m.s && m.w && m.y) || (m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) ||
      (m.s && m.v && m.w && m.y) || (m.r && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.q && m.v && m.x && m.y) ||
      (m.s && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.v && m.w) || (m.r && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.q && m.v && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula16 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.w || m.x,
   (m.p && m.r) || m.u || (m.q && m.r && m.t) || (m.r && m.s && m.t) ||
      (m.p && m.q && m.v) || (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.t && m.x) ||
      (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.t && m.w && m.x) || (m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.p && m.q && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.r && m.x && m.y) || (m.q && m.s && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.t && m.v) || (m.p && m.q && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.p && m.x) || (m.r && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.u && m.v && m.w && m.x) || m.y⟩

def formula17 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.s && m.t && m.w && m.x) || (m.p && m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.r && m.t && m.y) || (m.r && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.q && m.v && m.x) || (m.r && m.w && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula18 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.s && m.t && m.w && m.x) || (m.p && m.v && m.w && m.x) ||
      (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) ||
      (m.p && m.r && m.t && m.y) || (m.r && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.q && m.s && m.x && m.y) || (m.q && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.q && m.v && m.x) || (m.r && m.w && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula19 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.p && m.t) || (m.q && m.t) || (m.s && m.t) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.w && m.x),
   (m.p && m.q && m.u) || (m.r && m.u) || (m.p && m.q && m.s) || (m.r && m.s) ||
      (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.q && m.t) || (m.r && m.t) ||
      (m.p && m.u && m.t) || (m.u && m.s && m.t) || m.v || (m.p && m.q && m.w) ||
      (m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.u && m.s && m.w) || (m.t && m.w) || (m.q && m.u && m.x) || (m.q && m.s && m.x) ||
      (m.u && m.s && m.x) || (m.u && m.t && m.x) || (m.q && m.w && m.x) || (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.q && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) ||
      (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.u && m.s && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.r && m.s && m.x) || (m.q && m.u && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.t && m.x) ||
      (m.s && m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.u && m.s && m.v && m.x) ||
      (m.u && m.t && m.v && m.x) || (m.r && m.w && m.x) || (m.u && m.w && m.x) || (m.q && m.v && m.w && m.x) ||
      (m.s && m.v && m.w && m.x) || m.y⟩

def formula20 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.s && m.t && m.w && m.x) || (m.p && m.v && m.w && m.x) || (m.s && m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.p && m.r && m.t && m.y) ||
      (m.r && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.q && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.x) || (m.q && m.r && m.x) || (m.s && m.x) || (m.q && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula21 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.s && m.t && m.w && m.x) || (m.p && m.v && m.w && m.x) || (m.s && m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.p && m.r && m.t && m.y) ||
      (m.r && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) ||
      (m.q && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.x) || (m.q && m.r && m.x) || (m.s && m.x) || (m.q && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula22 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.w ||
      m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.t && m.w && m.x) ||
      (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) ||
      (m.p && m.q && m.t && m.y) || (m.r && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.s && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.r && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula23 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.w ||
      m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.s && m.w && m.x) || (m.t && m.w && m.x) ||
      (m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) ||
      (m.p && m.q && m.t && m.y) || (m.r && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.s && m.v && m.w && m.y) || (m.q && m.s && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.q && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.r && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.p && m.x) || (m.q && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.q && m.u && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.u && m.v && m.w && m.x) || m.y⟩

def formula24 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.p && m.q && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.s && m.t && m.x) || (m.r && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.t && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.r && m.s && m.t && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.r && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.s && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y) ||
      (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.u && m.v && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula25 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.r && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x) || (m.q && m.u && m.x && m.y) || (m.u && m.s && m.x && m.y),
   (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.u && m.t && m.v && m.w) || (m.r && m.x) || (m.u && m.x) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula26 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.r && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.x) || (m.q && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.s && m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || (m.t && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.u && m.t && m.v && m.w) || (m.r && m.x) || (m.u && m.x) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula27 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.p && m.q && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.s && m.t && m.x) || (m.r && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.t && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.r && m.s && m.t && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) ||
      (m.r && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.s && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y) ||
      (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.u && m.v && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula28 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.r && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x) || (m.q && m.u && m.x && m.y) || (m.u && m.s && m.x && m.y),
   (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.u && m.t && m.v && m.w) || (m.r && m.x) || (m.u && m.x) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula29 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.p && m.t) || (m.q && m.t) || (m.r && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.x) || (m.q && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.s && m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || (m.t && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.p && m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.r && m.u && m.s && m.t) || (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.q && m.u && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.r && m.t && m.v && m.w) ||
      (m.u && m.t && m.v && m.w) || (m.r && m.x) || (m.u && m.x) || (m.q && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula30 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.p && m.q && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.q && m.t && m.v) ||
      (m.r && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.s && m.t && m.x) || (m.r && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.t && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) || (m.r && m.s && m.t && m.y) || (m.q && m.r && m.w && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.r && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.t && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) || (m.q && m.s && m.t) ||
      (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.u && m.v && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula31 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.t && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.t && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.v && m.w && m.x) || m.y⟩

def formula32 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.q && m.s && m.x) || (m.p && m.r && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.t && m.x && m.y) || (m.v && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.v && m.x) || m.y⟩

def formula33 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
   (m.p && m.q && m.u) || (m.r && m.u) || (m.p && m.q && m.s) || (m.r && m.s) ||
      (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.t) || (m.q && m.t) ||
      (m.r && m.t) || (m.u && m.s && m.t) || m.v || (m.p && m.q && m.w) ||
      (m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.u && m.s && m.w) || (m.u && m.t && m.w) || (m.p && m.q && m.x) || (m.r && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.s && m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || (m.t && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.q && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.u && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.p && m.q && m.v && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.u && m.t && m.v && m.w) || (m.u && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.t && m.x) ||
      (m.p && m.q && m.v && m.x) || (m.r && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula34 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.t && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.t && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.v && m.w && m.x) || m.y⟩

def formula35 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.q && m.s && m.x) || (m.p && m.r && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.s && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.t && m.x && m.y) || (m.v && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.v && m.x) || m.y⟩

def formula36 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.q && m.t) || (m.s && m.t) || (m.p && m.w) ||
      (m.q && m.w) || (m.s && m.w) || (m.t && m.w) || m.x,
   (m.p && m.q && m.u) || (m.r && m.u) || (m.p && m.q && m.s) || (m.r && m.s) ||
      (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.p && m.t) || (m.q && m.t) ||
      (m.r && m.t) || (m.u && m.s && m.t) || m.v || (m.p && m.q && m.w) ||
      (m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.u && m.s && m.w) || (m.u && m.t && m.w) || (m.p && m.q && m.x) || (m.r && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.s && m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || (m.t && m.w && m.x),
   (m.p && m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.u && m.s && m.t) || (m.q && m.u && m.s && m.t) ||
      (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.q && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.q && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.u && m.w) ||
      (m.q && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.u && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.p && m.q && m.v && m.w) ||
      (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) ||
      (m.u && m.s && m.v && m.w) || (m.q && m.t && m.v && m.w) || (m.u && m.t && m.v && m.w) || (m.u && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.t && m.x) ||
      (m.p && m.q && m.v && m.x) || (m.r && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula37 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) ||
      (m.q && m.s && m.t && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.t && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.s && m.v && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) ||
      (m.s && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) || (m.t && m.v && m.x && m.y) ||
      (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.v && m.w && m.x) || m.y⟩

def formula38 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   m.u || (m.p && m.q && m.t) || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.r && m.v) || (m.q && m.s && m.v) || (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.v && m.w) || (m.q && m.s && m.x) || (m.p && m.r && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.q && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.t && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.t && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.p && m.s && m.t) ||
      (m.q && m.s && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.t && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.v && m.x) || m.y⟩

def formula39 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.p && m.q && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.v && m.w) || (m.p && m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.q && m.s && m.w && m.x) || (m.q && m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) ||
      (m.q && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.s && m.t && m.v && m.y) ||
      (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.r && m.s && m.w && m.y) ||
      (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) ||
      (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.s && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.u && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.t && m.w) || (m.r && m.u && m.t && m.w) ||
      (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.q && m.x) || (m.s && m.x) || (m.t && m.x) ||
      (m.p && m.v && m.x) || (m.r && m.u && m.v && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula40 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.p && m.t) || (m.q && m.t) || (m.s && m.t) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.q && m.t) || (m.r && m.t) || (m.p && m.u && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x) || (m.q && m.u && m.x && m.y) || (m.u && m.s && m.x && m.y),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) ||
      (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.u && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.r && m.x) ||
      (m.u && m.x) || (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) ||
      (m.q && m.v && m.w && m.x) || m.y⟩

def formula41 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.p && m.t) || (m.q && m.t) || (m.s && m.t) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.q && m.t) || (m.r && m.t) || (m.p && m.u && m.t) || (m.u && m.s && m.t) ||
      m.v || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.q && m.x) || (m.q && m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) ||
      (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) || (m.r && m.u && m.t && m.v) || (m.q && m.s && m.t && m.v) ||
      (m.r && m.s && m.t && m.v) || (m.u && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) ||
      (m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.r && m.s && m.t && m.w) ||
      (m.u && m.s && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.r && m.x) ||
      (m.u && m.x) || (m.q && m.s && m.x) || (m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) ||
      (m.q && m.v && m.w && m.x) || m.y⟩

def formula42 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.r) || m.u || (m.r && m.t) || (m.p && m.q && m.v) ||
      (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.p && m.q && m.s && m.w) ||
      (m.q && m.t && m.w) || (m.q && m.v && m.w) || (m.r && m.v && m.w) || (m.p && m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.r && m.v && m.x) ||
      (m.r && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) ||
      (m.p && m.q && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.s && m.t && m.v && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.r && m.s && m.w && m.y) || (m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) ||
      (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) ||
      (m.s && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.p && m.t && m.v) || (m.r && m.u && m.t && m.v) ||
      (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.q && m.x) ||
      (m.s && m.x) || (m.p && m.t && m.x) || (m.r && m.u && m.t && m.x) || (m.p && m.v && m.x) ||
      (m.r && m.u && m.v && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula43 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.t || m.w || m.x,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || m.t || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.q && m.t) || (m.r && m.t) || (m.u && m.t) || m.v ||
      (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) || (m.t && m.w) ||
      (m.p && m.q && m.x) || (m.p && m.s && m.x) || (m.t && m.x) || (m.q && m.w && m.x) ||
      (m.s && m.w && m.x) || (m.q && m.u && m.x && m.y) || (m.u && m.s && m.x && m.y),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.r && m.t && m.v) || (m.u && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.r && m.x) ||
      (m.u && m.x) || (m.q && m.s && m.x) || (m.p && m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) ||
      (m.q && m.v && m.w && m.x) || m.y⟩

def formula44 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || m.t || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.r) || (m.p && m.q && m.u) || (m.q && m.r && m.u) || (m.p && m.q && m.s) ||
      (m.p && m.r && m.s) || (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.r && m.u && m.s) ||
      (m.q && m.t) || (m.r && m.t) || (m.u && m.t) || m.v ||
      (m.p && m.q && m.w) || (m.q && m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.u && m.s && m.w) || (m.t && m.w) ||
      (m.p && m.q && m.x) || (m.q && m.r && m.x) || (m.p && m.s && m.x) || (m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.t && m.x) || (m.q && m.w && m.x) || (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.r && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.r && m.t && m.v) || (m.u && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.p && m.r && m.w) || (m.p && m.u && m.w) || (m.r && m.u && m.w) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.r && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.r && m.x) ||
      (m.u && m.x) || (m.q && m.s && m.x) || (m.p && m.q && m.t && m.x) || (m.p && m.q && m.v && m.x) ||
      (m.q && m.v && m.w && m.x) || m.y⟩

def formula45 (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.s ||
      m.w || m.x,
   (m.p && m.r) || m.u || (m.q && m.r && m.t) || (m.r && m.s && m.t) ||
      (m.p && m.q && m.v) || (m.q && m.r && m.v) || (m.q && m.s && m.v) || (m.r && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) || (m.q && m.v && m.w) ||
      (m.r && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.r && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.q && m.s && m.w && m.x) || (m.p && m.q && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.p && m.q && m.t && m.y) ||
      (m.q && m.s && m.t && m.y) || (m.q && m.r && m.w && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.r && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) ||
      (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) ||
      (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y) ||
      (m.v && m.w && m.x && m.y),
   (m.p && m.q) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) ||
      (m.r && m.s) || m.t || m.v || (m.p && m.w) ||
      (m.q && m.w) || (m.r && m.w) || (m.s && m.w) || (m.p && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.q && m.r && m.s) || (m.q && m.t) || (m.p && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.r && m.u && m.s && m.v) || (m.t && m.v) || (m.p && m.q && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.r && m.u && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.q && m.x) || (m.s && m.x) || (m.t && m.x) ||
      (m.p && m.v && m.x) || (m.r && m.u && m.v && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula46 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.w && m.x) || (m.q && m.v && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.p && m.r && m.t && m.y) ||
      (m.r && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.s && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.w && m.x) || (m.v && m.w && m.x) ||
      m.y⟩

def formula47 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.s && m.t && m.w) || (m.q && m.s && m.x) || (m.p && m.r && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.p && m.r && m.t && m.x) || (m.r && m.s && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.p && m.r && m.t && m.y) ||
      (m.r && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.s && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.q && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.v && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.s && m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.v && m.w) ||
      (m.s && m.v && m.w) || (m.q && m.x) || (m.r && m.x) || (m.s && m.x) ||
      (m.t && m.x) || (m.v && m.x) || m.y⟩

def formula48 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || (m.p && m.t) || (m.q && m.t) || (m.s && m.t) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || m.x,
   (m.p && m.q && m.u) || (m.r && m.u) || (m.p && m.q && m.s) || (m.r && m.s) ||
      (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.q && m.t) || (m.r && m.t) ||
      (m.p && m.u && m.t) || (m.u && m.s && m.t) || m.v || (m.p && m.q && m.w) ||
      (m.r && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.u && m.s && m.w) || (m.t && m.w) || (m.p && m.q && m.x) || (m.r && m.x) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.p && m.t && m.x) || (m.s && m.t && m.x) ||
      (m.q && m.w && m.x) || (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.q && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.p && m.r && m.t && m.v) || (m.q && m.r && m.t && m.v) ||
      (m.p && m.u && m.t && m.v) || (m.q && m.u && m.t && m.v) || (m.q && m.s && m.t && m.v) || (m.r && m.s && m.t && m.v) ||
      (m.u && m.s && m.t && m.v) || (m.p && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.p && m.q && m.t && m.w) || (m.p && m.r && m.t && m.w) ||
      (m.q && m.r && m.t && m.w) || (m.q && m.u && m.t && m.w) || (m.q && m.s && m.t && m.w) || (m.u && m.s && m.t && m.w) ||
      (m.p && m.q && m.v && m.w) || (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) || (m.q && m.u && m.v && m.w) ||
      (m.q && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.u && m.x) || (m.q && m.s && m.x) ||
      (m.r && m.s && m.x) || (m.q && m.t && m.x) || (m.r && m.t && m.x) || (m.p && m.q && m.v && m.x) ||
      (m.r && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula49 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.t ||
      m.w || m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.p && m.q && m.t && m.y) || (m.p && m.r && m.t && m.y) ||
      (m.q && m.r && m.t && m.y) || (m.q && m.s && m.t && m.y) || (m.r && m.s && m.t && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.s && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) ||
      (m.s && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.p && m.r && m.t) || (m.r && m.s && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) ||
      (m.p && m.t && m.v) || (m.s && m.t && m.v) || (m.p && m.q && m.w) || (m.p && m.r && m.w) ||
      (m.q && m.r && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.r && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.v && m.w) || (m.q && m.u && m.v && m.w) || (m.s && m.v && m.w) ||
      (m.q && m.x) || (m.p && m.r && m.x) || (m.s && m.x) || (m.p && m.t && m.x) ||
      (m.p && m.v && m.x) || (m.r && m.w && m.x) || (m.v && m.w && m.x) || m.y⟩

def formula50 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.w,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.q && m.t && m.v) || (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.t && m.w) || (m.q && m.v && m.w) || (m.q && m.s && m.x) || (m.p && m.r && m.s && m.x) ||
      (m.q && m.t && m.x) || (m.r && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.q && m.t && m.y) || (m.r && m.t && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) ||
      (m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.t && m.x && m.y) || (m.v && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.r && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.v && m.x) || m.y⟩

def formula51 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.w,
   (m.p && m.q) || m.r || m.u || (m.p && m.s) ||
      (m.q && m.s) || m.t || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.u) || (m.r && m.u) || (m.p && m.q && m.s) || (m.r && m.s) ||
      (m.p && m.u && m.s) || (m.q && m.u && m.s) || (m.q && m.t) || (m.r && m.t) ||
      (m.u && m.t) || m.v || (m.p && m.q && m.w) || (m.r && m.w) ||
      (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) || (m.u && m.s && m.w) ||
      (m.t && m.w) || (m.p && m.q && m.x) || (m.r && m.x) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.t && m.x) || (m.q && m.w && m.x) || (m.s && m.w && m.x),
   (m.p && m.q && m.s && m.v) || (m.p && m.r && m.s && m.v) || (m.q && m.r && m.s && m.v) || (m.p && m.u && m.s && m.v) ||
      (m.q && m.u && m.s && m.v) || (m.p && m.q && m.t && m.v) || (m.r && m.t && m.v) || (m.u && m.t && m.v) ||
      (m.q && m.s && m.t && m.v) || (m.p && m.u && m.w) || (m.q && m.r && m.u && m.w) || (m.p && m.q && m.s && m.w) ||
      (m.r && m.s && m.w) || (m.q && m.u && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.u && m.t && m.w) || (m.p && m.q && m.v && m.w) || (m.p && m.r && m.v && m.w) || (m.q && m.r && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.q && m.s && m.v && m.w) || (m.u && m.s && m.v && m.w) || (m.u && m.x) ||
      (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) || (m.r && m.t && m.x) ||
      (m.p && m.q && m.v && m.x) || (m.r && m.v && m.x) || (m.q && m.v && m.w && m.x) || m.y⟩

def formula52 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.w ||
      m.x,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.p && m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.s && m.t && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.q && m.s && m.y) ||
      (m.p && m.r && m.s && m.y) || (m.q && m.r && m.s && m.y) || (m.p && m.q && m.t && m.y) || (m.r && m.t && m.y) ||
      (m.q && m.s && m.t && m.y) || (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) ||
      (m.s && m.t && m.w && m.y) || (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) ||
      (m.p && m.t && m.x && m.y) || (m.s && m.t && m.x && m.y) || (m.p && m.v && m.x && m.y) || (m.s && m.v && m.x && m.y) ||
      (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y) || (m.v && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.x) || (m.s && m.x) || (m.w && m.x),
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.r && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.q && m.x) || (m.p && m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.v && m.w && m.x) || m.y⟩

def formula53 (m : Mask) : Out :=
  ⟨m.p || m.q || m.s || m.w,
   m.u || (m.p && m.q && m.v) || (m.r && m.v) || (m.q && m.s && m.v) ||
      (m.p && m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) || (m.r && m.t && m.w) ||
      (m.q && m.v && m.w) || (m.q && m.s && m.x) || (m.p && m.r && m.s && m.x) || (m.q && m.t && m.x) ||
      (m.r && m.t && m.x) || (m.q && m.v && m.x) || (m.p && m.q && m.s && m.y) || (m.p && m.r && m.s && m.y) ||
      (m.q && m.r && m.s && m.y) || (m.p && m.q && m.t && m.y) || (m.r && m.t && m.y) || (m.q && m.s && m.t && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y) || (m.s && m.t && m.w && m.y) ||
      (m.p && m.v && m.w && m.y) || (m.s && m.v && m.w && m.y) || (m.p && m.s && m.x && m.y) || (m.t && m.x && m.y) ||
      (m.v && m.x && m.y) || (m.s && m.w && m.x && m.y),
   (m.p && m.q) || m.r || (m.p && m.s) || (m.q && m.s) ||
      m.t || m.v || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || m.x,
   (m.p && m.q && m.s) || (m.p && m.r && m.s) || (m.q && m.r && m.s) || (m.q && m.t) ||
      (m.r && m.t) || (m.p && m.s && m.v) || (m.q && m.u && m.s && m.v) || (m.t && m.v) ||
      (m.p && m.q && m.w) || (m.p && m.r && m.w) || (m.q && m.r && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.t && m.w) || (m.p && m.v && m.w) ||
      (m.q && m.u && m.v && m.w) || (m.s && m.v && m.w) || (m.q && m.x) || (m.r && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.v && m.x) || m.y⟩

def layer (f g h : Bool) (cd db : Target) : Mask → Out :=
  match f,g,h,cd,db with
  | false, false, false, .first, .first => formula0
  | false, false, false, .first, .middle => formula1
  | false, false, false, .first, .last => formula2
  | false, false, false, .middle, .first => formula3
  | false, false, false, .last, .first => formula4
  | true, false, false, .first, .first => formula5
  | true, false, false, .first, .middle => formula6
  | true, false, false, .first, .last => formula7
  | true, false, false, .middle, .first => formula8
  | true, false, false, .middle, .middle => formula9
  | true, false, false, .last, .first => formula10
  | true, false, false, .last, .middle => formula11
  | false, true, false, .first, .first => formula12
  | false, true, false, .first, .middle => formula13
  | false, true, false, .first, .last => formula14
  | false, true, false, .middle, .first => formula15
  | false, true, false, .last, .first => formula16
  | true, true, false, .first, .first => formula17
  | true, true, false, .first, .middle => formula18
  | true, true, false, .first, .last => formula19
  | true, true, false, .middle, .first => formula20
  | true, true, false, .middle, .middle => formula21
  | true, true, false, .last, .first => formula22
  | true, true, false, .last, .middle => formula23
  | false, false, true, .first, .first => formula24
  | false, false, true, .first, .middle => formula25
  | false, false, true, .first, .last => formula26
  | false, false, true, .middle, .first => formula27
  | false, false, true, .middle, .middle => formula28
  | false, false, true, .middle, .last => formula29
  | false, false, true, .last, .first => formula30
  | true, false, true, .first, .first => formula31
  | true, false, true, .first, .middle => formula32
  | true, false, true, .first, .last => formula33
  | true, false, true, .middle, .first => formula34
  | true, false, true, .middle, .middle => formula35
  | true, false, true, .middle, .last => formula36
  | true, false, true, .last, .first => formula37
  | true, false, true, .last, .middle => formula38
  | false, true, true, .first, .first => formula39
  | false, true, true, .first, .middle => formula40
  | false, true, true, .first, .last => formula41
  | false, true, true, .middle, .first => formula42
  | false, true, true, .middle, .middle => formula43
  | false, true, true, .middle, .last => formula44
  | false, true, true, .last, .first => formula45
  | true, true, true, .first, .first => formula46
  | true, true, true, .first, .middle => formula47
  | true, true, true, .first, .last => formula48
  | true, true, true, .middle, .first => formula49
  | true, true, true, .middle, .middle => formula50
  | true, true, true, .middle, .last => formula51
  | true, true, true, .last, .first => formula52
  | true, true, true, .last, .middle => formula53
  | _, _, _, _, _ => fun _ => ⟨false,false,false,false⟩

theorem bit_and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind

theorem bit_or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

def pointwise (f g h : Bool) (cd db : Target) (L : Mask → Out) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f g h cd db m k) + newCost (L (more f g h cd db m k)) k ≤
      count (L m)

def caps (f g h : Bool) (cd db : Target) (L : Mask → Out) : Prop :=
  ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let n := count (ban f g h cd db m)
    ((L m).a → 1 ≤ n) ∧ ((L m).b → (if early f db then 4 else 2) ≤ n) ∧
    ((L m).c → (if early f db then 2 else 3) ≤ n) ∧ ((L m).d → (if early f db then 3 else 4) ≤ n)

end RA.Basin
