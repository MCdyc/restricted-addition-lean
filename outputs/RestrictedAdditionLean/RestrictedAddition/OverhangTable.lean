import RestrictedAddition.OverhangDefs

namespace RA.Overhang

/-- Positive formulas in coordinate order A,B,C,D.
The last two input bits encode the additional split or splits. -/
def layer (m : Mode) (g : Bool) (s : Mask) : Out :=
  match m, g with
  | .ac, false =>
    ⟨s.r || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.s && s.v && s.w) ||
      (s.p && s.t && s.v && s.w) || (s.q && s.v && s.x) || (s.p && s.u && s.v && s.x) ||
      (s.p && s.s && s.v && s.x) || (s.p && s.t && s.v && s.x) || (s.p && s.s && s.w && s.x) ||
      (s.p && s.t && s.w && s.x) || (s.q && s.v && s.y) || (s.p && s.u && s.v && s.y) ||
      (s.p && s.s && s.v && s.y) || (s.p && s.t && s.v && s.y) || (s.p && s.s && s.w && s.y) ||
      (s.p && s.t && s.w && s.y) || (s.s && s.w && s.j) || (s.t && s.w && s.j) ||
      (s.u && s.v && s.x && s.j) || (s.s && s.v && s.x && s.j) || (s.t && s.v && s.x && s.j) ||
      (s.u && s.w && s.x && s.j) || (s.u && s.v && s.y && s.j) || (s.s && s.v && s.y && s.j) ||
      (s.t && s.v && s.y && s.j) || (s.u && s.w && s.y && s.j),
     (s.p && s.s) || (s.q && s.s) || s.t || (s.p && s.q && s.v) || (s.p && s.u && s.v) ||
      (s.q && s.u && s.v) || (s.s && s.w) || (s.p && s.v && s.w) || (s.u && s.v && s.w) ||
      (s.p && s.q && s.x) || (s.p && s.u && s.x) || (s.q && s.u && s.x) || (s.p && s.v && s.x) ||
      (s.u && s.v && s.x) || (s.s && s.v && s.x) || (s.p && s.w && s.x) || (s.u && s.w && s.x) ||
      (s.p && s.q && s.y) || (s.p && s.u && s.y) || (s.q && s.u && s.y) || (s.p && s.v && s.y) ||
      (s.u && s.v && s.y) || (s.s && s.v && s.y) || (s.p && s.w && s.y) || (s.u && s.w && s.y) ||
      (s.q && s.j) || (s.u && s.j) || (s.s && s.j) || (s.w && s.j) || (s.v && s.x && s.j) ||
      (s.v && s.y && s.j),
     s.p || s.q || s.u || s.s || s.v || s.w || s.x || s.j,
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.u && s.s) || (s.p && s.v) || (s.q && s.v) ||
      (s.u && s.v) || (s.s && s.v) || (s.p && s.w) || (s.u && s.w) || (s.v && s.w) || (s.p && s.x) ||
      (s.q && s.x) || (s.u && s.x) || (s.s && s.x) || (s.v && s.x) || (s.w && s.x) || s.y ||
      (s.p && s.j) || (s.u && s.t && s.j) || (s.v && s.j) || (s.x && s.j)⟩
  | .ac, true =>
    ⟨s.r || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.t && s.v && s.w) || (s.q && s.v && s.x) ||
      (s.p && s.u && s.v && s.x) || (s.p && s.s && s.v && s.x) || (s.p && s.t && s.v && s.x) ||
      (s.p && s.s && s.w && s.x) || (s.p && s.t && s.w && s.x) || (s.q && s.v && s.y) ||
      (s.p && s.u && s.v && s.y) || (s.p && s.s && s.v && s.y) || (s.p && s.t && s.v && s.y) ||
      (s.p && s.s && s.w && s.y) || (s.p && s.t && s.w && s.y) || (s.s && s.w && s.j) ||
      (s.t && s.w && s.j) || (s.u && s.v && s.x && s.j) || (s.s && s.v && s.x && s.j) ||
      (s.t && s.v && s.x && s.j) || (s.u && s.w && s.x && s.j) || (s.u && s.v && s.y && s.j) ||
      (s.s && s.v && s.y && s.j) || (s.t && s.v && s.y && s.j) || (s.u && s.w && s.y && s.j),
     (s.p && s.s) || (s.q && s.s) || s.t || (s.p && s.q && s.v) || (s.p && s.u && s.v) ||
      (s.q && s.u && s.v) || (s.s && s.w) || (s.p && s.v && s.w) || (s.u && s.v && s.w) ||
      (s.p && s.q && s.x) || (s.p && s.u && s.x) || (s.q && s.u && s.x) || (s.s && s.x) ||
      (s.p && s.v && s.x) || (s.u && s.v && s.x) || (s.p && s.w && s.x) || (s.u && s.w && s.x) ||
      (s.p && s.q && s.y) || (s.p && s.u && s.y) || (s.q && s.u && s.y) || (s.p && s.v && s.y) ||
      (s.u && s.v && s.y) || (s.s && s.v && s.y) || (s.p && s.w && s.y) || (s.u && s.w && s.y) ||
      (s.q && s.j) || (s.u && s.j) || (s.s && s.j) || (s.w && s.j) || (s.v && s.x && s.j) ||
      (s.v && s.y && s.j),
     s.p || s.q || s.u || s.s || s.v || s.w || s.x || s.j,
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.u && s.s) || (s.p && s.v) || (s.q && s.v) ||
      (s.u && s.v) || (s.s && s.v) || (s.p && s.w) || (s.u && s.w) || (s.v && s.w) || (s.p && s.x) ||
      (s.q && s.x) || (s.u && s.x) || (s.v && s.x) || (s.w && s.x) || s.y || (s.p && s.j) ||
      (s.u && s.t && s.j) || (s.v && s.j) || (s.x && s.j)⟩
  | .ad, false =>
    ⟨s.r || (s.q && s.w) || (s.p && s.u && s.w) || (s.q && s.v && s.x) || (s.p && s.u && s.v && s.x) ||
      (s.p && s.s && s.v && s.x) || (s.p && s.t && s.v && s.x) || (s.p && s.s && s.w && s.x) ||
      (s.p && s.t && s.w && s.x) || (s.q && s.v && s.y) || (s.p && s.u && s.v && s.y) ||
      (s.p && s.s && s.v && s.y) || (s.p && s.t && s.v && s.y) || (s.p && s.s && s.w && s.y) ||
      (s.p && s.t && s.w && s.y) || (s.s && s.w && s.j) || (s.t && s.w && s.j) ||
      (s.u && s.v && s.x && s.j) || (s.s && s.v && s.x && s.j) || (s.t && s.v && s.x && s.j) ||
      (s.u && s.w && s.x && s.j) || (s.u && s.v && s.y && s.j) || (s.s && s.v && s.y && s.j) ||
      (s.t && s.v && s.y && s.j) || (s.u && s.w && s.y && s.j),
     (s.p && s.s) || (s.q && s.s) || s.t || (s.p && s.q && s.v) || (s.p && s.u && s.v) ||
      (s.q && s.u && s.v) || (s.s && s.w) || (s.p && s.v && s.w) || (s.u && s.v && s.w) ||
      (s.p && s.q && s.x) || (s.p && s.u && s.x) || (s.q && s.u && s.x) || (s.p && s.v && s.x) ||
      (s.u && s.v && s.x) || (s.s && s.v && s.x) || (s.p && s.w && s.x) || (s.u && s.w && s.x) ||
      (s.p && s.q && s.y) || (s.p && s.u && s.y) || (s.q && s.u && s.y) || (s.p && s.v && s.y) ||
      (s.u && s.v && s.y) || (s.s && s.v && s.y) || (s.p && s.w && s.y) || (s.u && s.w && s.y) ||
      (s.q && s.j) || (s.u && s.j) || (s.s && s.j) || (s.w && s.j) || (s.v && s.x && s.j) ||
      (s.v && s.y && s.j),
     s.p || s.q || s.u || s.s || s.v || s.w || s.x || s.j,
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.u && s.s) || (s.p && s.v) || (s.q && s.v) ||
      (s.u && s.v) || (s.s && s.v) || (s.p && s.w) || (s.u && s.w) || (s.v && s.w) || (s.p && s.x) ||
      (s.q && s.x) || (s.u && s.x) || (s.s && s.x) || (s.v && s.x) || (s.w && s.x) || s.y ||
      (s.p && s.j) || (s.u && s.t && s.j) || (s.v && s.j) || (s.x && s.j)⟩
  | .ad, true =>
    ⟨s.r || (s.q && s.w) || (s.p && s.u && s.w) || (s.q && s.v && s.x) || (s.p && s.u && s.v && s.x) ||
      (s.p && s.s && s.v && s.x) || (s.p && s.t && s.v && s.x) || (s.p && s.s && s.w && s.x) ||
      (s.p && s.t && s.w && s.x) || (s.q && s.v && s.y) || (s.p && s.u && s.v && s.y) ||
      (s.p && s.s && s.v && s.y) || (s.p && s.t && s.v && s.y) || (s.p && s.s && s.w && s.y) ||
      (s.p && s.t && s.w && s.y) || (s.s && s.w && s.j) || (s.t && s.w && s.j) ||
      (s.u && s.v && s.x && s.j) || (s.s && s.v && s.x && s.j) || (s.t && s.v && s.x && s.j) ||
      (s.u && s.w && s.x && s.j) || (s.u && s.v && s.y && s.j) || (s.s && s.v && s.y && s.j) ||
      (s.t && s.v && s.y && s.j) || (s.u && s.w && s.y && s.j),
     (s.p && s.s) || (s.q && s.s) || s.t || (s.p && s.q && s.v) || (s.p && s.u && s.v) ||
      (s.q && s.u && s.v) || (s.s && s.w) || (s.p && s.v && s.w) || (s.u && s.v && s.w) ||
      (s.p && s.q && s.x) || (s.p && s.u && s.x) || (s.q && s.u && s.x) || (s.s && s.x) ||
      (s.p && s.v && s.x) || (s.u && s.v && s.x) || (s.p && s.w && s.x) || (s.u && s.w && s.x) ||
      (s.p && s.q && s.y) || (s.p && s.u && s.y) || (s.q && s.u && s.y) || (s.p && s.v && s.y) ||
      (s.u && s.v && s.y) || (s.s && s.v && s.y) || (s.p && s.w && s.y) || (s.u && s.w && s.y) ||
      (s.q && s.j) || (s.u && s.j) || (s.s && s.j) || (s.w && s.j) || (s.v && s.x && s.j) ||
      (s.v && s.y && s.j),
     s.p || s.q || s.u || s.s || s.v || s.w || s.x || s.j,
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.u && s.s) || (s.p && s.v) || (s.q && s.v) ||
      (s.u && s.v) || (s.s && s.v) || (s.p && s.w) || (s.u && s.w) || (s.v && s.w) || (s.p && s.x) ||
      (s.q && s.x) || (s.u && s.x) || (s.v && s.x) || (s.w && s.x) || s.y || (s.p && s.j) ||
      (s.u && s.t && s.j) || (s.v && s.j) || (s.x && s.j)⟩
  | .back, false =>
    ⟨s.r || (s.p && s.t && s.v) || (s.q && s.t && s.v) || (s.q && s.w) || (s.p && s.u && s.w) ||
      (s.p && s.s && s.w) || (s.p && s.t && s.w) || (s.q && s.v && s.x) || (s.p && s.u && s.v && s.x) ||
      (s.p && s.s && s.v && s.x) || (s.p && s.q && s.v && s.y) || (s.p && s.u && s.v && s.y) ||
      (s.q && s.u && s.v && s.y) || (s.p && s.s && s.v && s.y) || (s.q && s.s && s.v && s.y) ||
      (s.p && s.q && s.v && s.j) || (s.p && s.u && s.v && s.j) || (s.q && s.u && s.v && s.j) ||
      (s.p && s.s && s.v && s.j) || (s.q && s.s && s.v && s.j) || (s.p && s.t && s.k) ||
      (s.p && s.q && s.x && s.k) || (s.p && s.u && s.x && s.k) || (s.q && s.u && s.x && s.k) ||
      (s.p && s.s && s.x && s.k) || (s.q && s.s && s.x && s.k) || (s.q && s.t && s.x && s.k) ||
      (s.q && s.y && s.k) || (s.p && s.u && s.y && s.k) || (s.p && s.s && s.y && s.k) ||
      (s.q && s.j && s.k) || (s.p && s.u && s.j && s.k) || (s.p && s.s && s.j && s.k),
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.p && s.s) || (s.q && s.s) || s.t ||
      (s.p && s.v) || (s.q && s.v) || (s.u && s.v) || (s.s && s.v) || (s.p && s.w) || (s.u && s.w) ||
      (s.s && s.w) || (s.v && s.w) || (s.p && s.x) || (s.q && s.x) || (s.u && s.x) || (s.s && s.x) ||
      (s.v && s.x) || (s.w && s.x) || (s.p && s.j) || (s.u && s.j) || (s.s && s.j) || (s.v && s.j) ||
      (s.x && s.j) || (s.p && s.k) || (s.u && s.k) || (s.s && s.k) || (s.v && s.k) || (s.x && s.k),
     s.p || s.q || s.u || s.s || s.v || s.w || s.x || s.j || s.k,
     (s.p && s.q && s.v) || (s.p && s.u && s.v) || (s.q && s.u && s.v) || (s.p && s.s && s.v) ||
      (s.q && s.s && s.v) || (s.p && s.v && s.w) || (s.u && s.v && s.w) || (s.s && s.v && s.w) ||
      (s.t && s.v && s.w) || (s.p && s.q && s.x) || (s.p && s.u && s.x) || (s.q && s.u && s.x) ||
      (s.p && s.s && s.x) || (s.q && s.s && s.x) || (s.p && s.t && s.x) || (s.q && s.t && s.x) ||
      (s.p && s.v && s.x) || (s.u && s.v && s.x) || (s.s && s.v && s.x) || (s.t && s.v && s.x) ||
      (s.p && s.w && s.x) || (s.u && s.w && s.x) || (s.s && s.w && s.x) || (s.t && s.w && s.x) || s.y ||
      (s.q && s.j) || (s.p && s.u && s.j) || (s.p && s.s && s.j) || (s.p && s.t && s.j) ||
      (s.p && s.v && s.j) || (s.u && s.v && s.j) || (s.s && s.v && s.j) || (s.t && s.v && s.j) ||
      (s.w && s.j) || (s.q && s.k) || (s.p && s.u && s.k) || (s.p && s.s && s.k) || (s.w && s.k) ||
      (s.p && s.x && s.k) || (s.u && s.x && s.k) || (s.s && s.x && s.k) || (s.t && s.x && s.k) ||
      (s.j && s.k)⟩
  | .back, true =>
    ⟨s.r || (s.p && s.t && s.v) || (s.q && s.t && s.v) || (s.q && s.w) || (s.p && s.u && s.w) ||
      (s.p && s.s && s.w) || (s.p && s.t && s.w) || (s.q && s.v && s.x) || (s.p && s.u && s.v && s.x) ||
      (s.p && s.s && s.v && s.x) || (s.p && s.q && s.v && s.y) || (s.p && s.u && s.v && s.y) ||
      (s.q && s.u && s.v && s.y) || (s.p && s.s && s.v && s.y) || (s.q && s.s && s.v && s.y) ||
      (s.p && s.q && s.v && s.j) || (s.p && s.u && s.v && s.j) || (s.q && s.u && s.v && s.j) ||
      (s.p && s.s && s.v && s.j) || (s.q && s.s && s.v && s.j) || (s.p && s.t && s.k) ||
      (s.p && s.q && s.x && s.k) || (s.p && s.u && s.x && s.k) || (s.q && s.u && s.x && s.k) ||
      (s.p && s.s && s.x && s.k) || (s.q && s.s && s.x && s.k) || (s.q && s.t && s.x && s.k) ||
      (s.q && s.y && s.k) || (s.p && s.u && s.y && s.k) || (s.p && s.s && s.y && s.k) ||
      (s.q && s.j && s.k) || (s.p && s.u && s.j && s.k) || (s.p && s.s && s.j && s.k),
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.p && s.s) || (s.q && s.s) || s.t ||
      (s.p && s.v) || (s.q && s.v) || (s.u && s.v) || (s.s && s.v) || (s.p && s.w) || (s.u && s.w) ||
      (s.s && s.w) || (s.v && s.w) || (s.p && s.x) || (s.q && s.x) || (s.u && s.x) || (s.s && s.x) ||
      (s.v && s.x) || (s.w && s.x) || (s.p && s.j) || (s.u && s.j) || (s.s && s.j) || (s.v && s.j) ||
      (s.x && s.j) || (s.p && s.k) || (s.u && s.k) || (s.s && s.k) || (s.v && s.k) || (s.x && s.k),
     s.p || s.q || s.u || s.s || s.v || s.w || s.x || s.j || s.k,
     (s.p && s.q && s.v) || (s.p && s.u && s.v) || (s.q && s.u && s.v) || (s.p && s.s && s.v) ||
      (s.q && s.s && s.v) || (s.p && s.v && s.w) || (s.u && s.v && s.w) || (s.s && s.v && s.w) ||
      (s.t && s.v && s.w) || (s.p && s.q && s.x) || (s.p && s.u && s.x) || (s.q && s.u && s.x) ||
      (s.p && s.s && s.x) || (s.q && s.s && s.x) || (s.p && s.t && s.x) || (s.q && s.t && s.x) ||
      (s.p && s.v && s.x) || (s.u && s.v && s.x) || (s.s && s.v && s.x) || (s.t && s.v && s.x) ||
      (s.p && s.w && s.x) || (s.u && s.w && s.x) || (s.s && s.w && s.x) || (s.t && s.w && s.x) || s.y ||
      (s.q && s.j) || (s.p && s.u && s.j) || (s.p && s.s && s.j) || (s.p && s.t && s.j) ||
      (s.p && s.v && s.j) || (s.u && s.v && s.j) || (s.s && s.v && s.j) || (s.t && s.v && s.j) ||
      (s.w && s.j) || (s.q && s.k) || (s.p && s.u && s.k) || (s.p && s.s && s.k) || (s.w && s.k) ||
      (s.p && s.x && s.k) || (s.u && s.x && s.k) || (s.s && s.x && s.k) || (s.t && s.x && s.k) ||
      (s.j && s.k)⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 8000000 in
theorem layer_mono (m : Mode) (g : Bool) {s t : Mask} (hle : le s t) :
    sub (layer m g s) (layer m g t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y,j,k⟩ := hle
  cases m <;> cases g <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem cap_all : ∀ (m : Mode) (g p q r u a b v w x y j z : Bool),
    let s : Mask := ⟨p,q,r,u,a,b,v,w,x,y,j,z⟩
    ((layer m g s).a → 4 ≤ count (ban m g s) + (caps m).a) ∧
    ((layer m g s).b → 4 ≤ count (ban m g s) + (caps m).b) ∧
    ((layer m g s).c → 4 ≤ count (ban m g s) + (caps m).c) ∧
    ((layer m g s).d → 4 ≤ count (ban m g s) + (caps m).d) := by
  intro m
  cases m <;> decide +kernel

theorem layer_cap (m : Mode) (g : Bool) (s : Mask) :
    ((layer m g s).a → 4 ≤ count (ban m g s) + (caps m).a) ∧
    ((layer m g s).b → 4 ≤ count (ban m g s) + (caps m).b) ∧
    ((layer m g s).c → 4 ≤ count (ban m g s) + (caps m).c) ∧
    ((layer m g s).d → 4 ≤ count (ban m g s) + (caps m).d) :=
  cap_all m g s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y s.j s.k

private def pointwise (m : Mode) (g z : Bool) : Prop :=
  ∀ p q r u a b v w x y j l n o d : Bool,
    let s : Mask := ⟨p,q,r,u,a,b,v,w,x,y,j,z⟩
    let k : Out := ⟨l,n,o,d⟩
    count (parents m g s k) + newCost (layer m g (more m g s k)) k ≤ count (layer m g s)

/- Eight kernel checks of 32,768 combinations of region and label bits.
The last input bit has no effect in either of the first two modes. -/
private theorem point_ac0 : pointwise .ac false false := by
  unfold pointwise
  decide +kernel

private theorem point_ac1 : pointwise .ac true false := by
  unfold pointwise
  decide +kernel

private theorem point_ad0 : pointwise .ad false false := by
  unfold pointwise
  decide +kernel

private theorem point_ad1 : pointwise .ad true false := by
  unfold pointwise
  decide +kernel

private theorem point_back00 : pointwise .back false false := by
  unfold pointwise
  decide +kernel

private theorem point_back01 : pointwise .back false true := by
  unfold pointwise
  decide +kernel

private theorem point_back10 : pointwise .back true false := by
  unfold pointwise
  decide +kernel

private theorem point_back11 : pointwise .back true true := by
  unfold pointwise
  decide +kernel

theorem layer_point (m : Mode) (g : Bool) (s : Mask) (k : Out) :
    count (parents m g s k) + newCost (layer m g (more m g s k)) k ≤ count (layer m g s) := by
  have all : ∀ z, pointwise m g z := by
    intro z
    cases m <;> cases g <;> cases z
    · exact point_ac0
    · exact point_ac0
    · exact point_ac1
    · exact point_ac1
    · exact point_ad0
    · exact point_ad0
    · exact point_ad1
    · exact point_ad1
    · exact point_back00
    · exact point_back01
    · exact point_back10
    · exact point_back11
  exact all s.k s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y s.j k.a k.b k.c k.d

end RA.Overhang
