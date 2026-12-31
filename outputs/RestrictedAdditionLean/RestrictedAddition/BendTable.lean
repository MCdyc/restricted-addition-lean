import RestrictedAddition.BendDefs

namespace RA.Bend

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
The four capacities are 0, 3, 2, 1. -/
def layer (g : Bool) (m : Mask) : Out :=
  match g with
  | false =>
    ⟨m.r || (m.q && m.t) || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.p && m.t && m.v) ||
      (m.p && m.u && m.w) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y),
     m.p || m.q || m.u || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) ||
      (m.p && m.t) || (m.u && m.t) || (m.s && m.t) || (m.p && m.v) || (m.q && m.v) ||
      (m.u && m.v) || (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) || (m.u && m.x) ||
      (m.s && m.x) || (m.v && m.x),
     (m.p && m.u && m.v) || (m.q && m.u && m.v) || (m.u && m.t && m.v) ||
      (m.u && m.s && m.v && m.w) || (m.q && m.x) || (m.p && m.u && m.x) || (m.p && m.s && m.x) ||
      (m.t && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.u && m.w && m.x) || (m.s && m.w && m.x) || m.y⟩
  | true =>
    ⟨m.r || (m.q && m.t) || (m.p && m.t && m.v) || (m.p && m.u && m.w) || (m.q && m.u && m.w) ||
      (m.p && m.s && m.w) || (m.p && m.t && m.w) || (m.q && m.s && m.x) ||
      (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.q && m.s && m.y) || (m.p && m.u && m.v && m.y) || (m.q && m.u && m.v && m.y) ||
      (m.p && m.s && m.v && m.y),
     m.p || m.q || m.u || m.s || m.t || m.v || m.x,
     (m.p && m.q) || (m.p && m.u) || (m.q && m.u) || (m.p && m.s) || (m.u && m.s) ||
      (m.p && m.t) || (m.u && m.t) || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) ||
      (m.s && m.v) || (m.t && m.v) || m.w || (m.p && m.x) || (m.u && m.x) || (m.v && m.x),
     (m.q && m.s) || (m.s && m.t) || (m.p && m.u && m.v) || (m.q && m.u && m.v) ||
      (m.p && m.s && m.v) || (m.u && m.t && m.v) || (m.q && m.x) || (m.p && m.u && m.x) ||
      (m.s && m.x) || (m.t && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.u && m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 4000000 in
theorem layer_mono (g : Bool) {s t : Mask} (inc : le s t) :
    sub (layer g s) (layer g t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  cases g <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ g p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer g m).a → 4 ≤ count (ban g m)) ∧
    ((layer g m).b → 1 ≤ count (ban g m)) ∧
    ((layer g m).c → 2 ≤ count (ban g m)) ∧
    ((layer g m).d → 3 ≤ count (ban g m)) := by
  decide +kernel

theorem layer_cap (g : Bool) (s : Mask) :
    ((layer g s).a → 4 ≤ count (ban g s)) ∧
    ((layer g s).b → 1 ≤ count (ban g s)) ∧
    ((layer g s).c → 2 ≤ count (ban g s)) ∧
    ((layer g s).d → 3 ≤ count (ban g s)) :=
  cap_all g s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (g : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents g m k) + newCost (layer g (more g m k)) k ≤ count (layer g m)

/- Each branch checks all 16,384 combinations of region and label bits. -/
private theorem point0 : pointwise false := by
  unfold pointwise
  decide +kernel

private theorem point1 : pointwise true := by
  unfold pointwise
  decide +kernel

theorem layer_point (g : Bool) (s : Mask) (k : Out) :
    count (parents g s k) + newCost (layer g (more g s k)) k ≤ count (layer g s) := by
  have all : pointwise g := by
    cases g
    · exact point0
    · exact point1
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Bend
