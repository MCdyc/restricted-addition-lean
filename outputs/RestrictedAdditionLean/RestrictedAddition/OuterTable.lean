import RestrictedAddition.OuterDefs

namespace RA.Outer

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
The two switches record the source orders at a and b. -/
def layer (f g : Bool) (m : Mask) : Out :=
  match f, g with
  | false, false =>
    ⟨m.r || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y),
     m.q || (m.p && m.s) || m.t || (m.p && m.u && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.s && m.w) || (m.p && m.u && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) || (m.u && m.v && m.y) ||
      (m.s && m.v && m.y),
     m.p || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | false, true =>
    ⟨m.r || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.t && m.w) ||
      (m.p && m.q && m.s && m.x) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) ||
      (m.q && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.u && m.w && m.y) ||
      (m.p && m.s && m.w && m.y),
     m.q || m.t || (m.p && m.u && m.v) || (m.p && m.s && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.s && m.w && m.x) || (m.p && m.u && m.y) || (m.s && m.y) ||
      (m.p && m.v && m.y) || (m.u && m.v && m.y),
     m.p || m.u || m.v || m.w || m.x,
     (m.p && m.u) || m.s || (m.p && m.v) || (m.u && m.v) || (m.u && m.t && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.u && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, false =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) || (m.q && m.v && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y),
     (m.p && m.q) || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || m.t || (m.p && m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.p && m.u && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) ||
      (m.u && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.q || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) ||
      (m.s && m.v) || (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.u && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, true =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.t && m.w) ||
      (m.p && m.q && m.u && m.s && m.x) || (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.q && m.u && m.s && m.y) || (m.q && m.v && m.y) ||
      (m.p && m.u && m.v && m.y) || (m.p && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y) || (m.p && m.s && m.w && m.y),
     (m.p && m.q) || (m.q && m.u) || m.t || (m.p && m.u && m.v) || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.p && m.w) || (m.u && m.w) || (m.s && m.v && m.w) ||
      (m.p && m.u && m.x) || (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.s && m.w && m.x) || (m.p && m.u && m.y) ||
      (m.s && m.y) || (m.p && m.v && m.y) || (m.u && m.v && m.y),
     m.p || m.q || m.u || m.v || m.w || m.x,
     (m.p && m.u) || m.s || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) || (m.u && m.t && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.u && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 1000000 in
theorem layer_mono (f g : Bool) {s t : Mask} (h : le s t) :
    sub (layer f g s) (layer f g t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := h
  cases f <;> cases g <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ f g p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f g m).a → 4 ≤ count (ban f g m)) ∧
    ((layer f g m).b → 3 ≤ count (ban f g m)) ∧
    ((layer f g m).c → 1 ≤ count (ban f g m)) ∧
    ((layer f g m).d → 2 ≤ count (ban f g m)) := by
  decide +kernel

theorem layer_cap (f g : Bool) (s : Mask) :
    ((layer f g s).a → 4 ≤ count (ban f g s)) ∧
    ((layer f g s).b → 3 ≤ count (ban f g s)) ∧
    ((layer f g s).c → 1 ≤ count (ban f g s)) ∧
    ((layer f g s).d → 2 ≤ count (ban f g s)) :=
  cap_all f g s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (f g : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f g m k) + newCost (layer f g (more f g m k)) k ≤ count (layer f g m)

/- Four kernel checks of 16,384 combinations of region and label bits. -/
private theorem point00 : pointwise false false := by
  unfold pointwise
  decide +kernel

private theorem point01 : pointwise false true := by
  unfold pointwise
  decide +kernel

private theorem point10 : pointwise true false := by
  unfold pointwise
  decide +kernel

private theorem point11 : pointwise true true := by
  unfold pointwise
  decide +kernel

theorem layer_point (f g : Bool) (s : Mask) (k : Out) :
    count (parents f g s k) + newCost (layer f g (more f g s k)) k ≤ count (layer f g s) := by
  have all : pointwise f g := by
    cases f <;> cases g
    · exact point00
    · exact point01
    · exact point10
    · exact point11
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Outer

