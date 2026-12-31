import RestrictedAddition.DropDefs

namespace RA.Drop

/-- Four monotone layers in row order A, B, C, D. The virtual transfer to D
    targets the earlier cone X when z is true and the later cone Y otherwise. -/
def layer (f g z : Bool) (m : Mask) : Out :=
  match f, g, z with
  | false, false, true =>
    ⟨m.r || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y),
     m.q || (m.p && m.s) || m.t || (m.p && m.u && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.s && m.w) || (m.p && m.u && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) ||
      (m.u && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | false, false, false =>
    ⟨m.r || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y),
     m.q || (m.p && m.s) || m.t || (m.p && m.u && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.s && m.w) || (m.p && m.u && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) ||
      (m.u && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | false, true, true =>
    ⟨m.r || (m.p && m.q && m.s) || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.s && m.w) ||
      (m.q && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.s && m.x) ||
      (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) || (m.p && m.u && m.v && m.y) ||
      (m.q && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.u && m.w && m.y),
     m.q || (m.p && m.s) || m.t || (m.p && m.u && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.s && m.w) || (m.p && m.u && m.x) || (m.s && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) ||
      (m.u && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.p && m.v) || (m.u && m.v) || (m.s && m.v) || (m.u && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | false, true, false =>
    ⟨m.r || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.t && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) ||
      (m.q && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.u && m.w && m.y) ||
      (m.p && m.s && m.w && m.y),
     m.q || m.t || (m.p && m.u && m.v) || (m.p && m.s && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.s && m.w && m.x) ||
      (m.p && m.u && m.y) || (m.s && m.y) || (m.p && m.v && m.y) || (m.u && m.v && m.y),
     m.p || m.u || m.v || m.w || m.x,
     (m.p && m.u) || m.s || (m.p && m.v) || (m.u && m.v) || (m.u && m.t && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.u && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, false, true =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) || (m.q && m.v && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y),
     (m.p && m.q) || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || m.t || (m.p && m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.p && m.u && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.u && m.y) || (m.p && m.v && m.y) || (m.u && m.v && m.y) ||
      (m.s && m.v && m.y),
     m.p || m.q || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.u && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, false, false =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) || (m.q && m.v && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y),
     (m.p && m.q) || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || m.t || (m.p && m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.p && m.u && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.u && m.y) || (m.p && m.v && m.y) || (m.u && m.v && m.y) ||
      (m.s && m.v && m.y),
     m.p || m.q || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.u && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, true, true =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.u && m.s && m.x) || (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) ||
      (m.p && m.q && m.u && m.s && m.y) || (m.q && m.v && m.y) || (m.p && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.u && m.w && m.y),
     (m.p && m.q) || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || m.t || (m.p && m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.p && m.u && m.x) || (m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.p && m.u && m.y) ||
      (m.p && m.v && m.y) || (m.u && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.q || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.u && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, true, false =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.t && m.w) ||
      (m.p && m.q && m.u && m.s && m.x) || (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.q && m.u && m.s && m.y) || (m.q && m.v && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y) || (m.p && m.s && m.w && m.y),
     (m.p && m.q) || (m.q && m.u) || m.t || (m.p && m.u && m.v) || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.p && m.w) || (m.u && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.q && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.s && m.w && m.x) || (m.p && m.u && m.y) || (m.s && m.y) || (m.p && m.v && m.y) ||
      (m.u && m.v && m.y),
     m.p || m.q || m.u || m.v || m.w || m.x,
     (m.p && m.u) || m.s || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) || (m.u && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.u && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 8000000 in
theorem layer_mono (f g z : Bool) {s t : Mask} (h : le s t) :
    sub (layer f g z s) (layer f g z t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := h
  cases f <;> cases g <;> cases z <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ f g z p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f g z m).a → 4 ≤ count (ban f g z m)) ∧
    ((layer f g z m).b → 3 ≤ count (ban f g z m)) ∧
    ((layer f g z m).c → 1 ≤ count (ban f g z m)) ∧
    ((layer f g z m).d → 2 ≤ count (ban f g z m)) := by
  intro f g z
  cases f <;> cases g <;> cases z <;> decide +kernel

theorem layer_cap (f g z : Bool) (s : Mask) :
    ((layer f g z s).a → 4 ≤ count (ban f g z s)) ∧
    ((layer f g z s).b → 3 ≤ count (ban f g z s)) ∧
    ((layer f g z s).c → 1 ≤ count (ban f g z s)) ∧
    ((layer f g z s).d → 2 ≤ count (ban f g z s)) :=
  cap_all f g z s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

def pointwise (f g z : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f g z m k) + newCost (layer f g z (more f g z m k)) k ≤ count (layer f g z m)

end RA.Drop
