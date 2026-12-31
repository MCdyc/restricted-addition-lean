import RestrictedAddition.SideDefs

namespace RA.Side

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
Each case is the chronological order of the three sends from a. -/
def layer (f : Order) (m : Mask) : Out :=
  match f with
  | .bcd =>
    ⟨m.u || (m.p && m.r && m.x) || (m.q && m.r && m.x) || (m.r && m.s && m.x) ||
      (m.r && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.r && m.w && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.q && m.t && m.w && m.x) || (m.r && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.p && m.w && m.y) || (m.q && m.w && m.y),
     (m.p && m.r && m.s) || (m.q && m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.s && m.w) || (m.p && m.s && m.x) ||
      (m.q && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) ||
      (m.p && m.w && m.x) || (m.q && m.w && m.x) || (m.p && m.s && m.y) || (m.q && m.s && m.y) ||
      (m.s && m.v && m.y) || (m.p && m.x && m.y) || (m.q && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     m.r || (m.p && m.s) || (m.q && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .bdc =>
    ⟨m.u || (m.r && m.w) || (m.r && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) ||
      (m.q && m.t && m.w && m.x) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.r && m.v && m.y) || (m.p && m.w && m.y) || (m.q && m.w && m.y),
     (m.r && m.s) || m.t || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.s && m.w) ||
      (m.p && m.r && m.x) || (m.q && m.r && m.x) || (m.p && m.s && m.x) || (m.q && m.s && m.x) ||
      (m.p && m.v && m.x) || (m.q && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) ||
      (m.q && m.w && m.x) || (m.p && m.s && m.y) || (m.q && m.s && m.y) || (m.s && m.v && m.y) ||
      (m.p && m.x && m.y) || (m.q && m.x && m.y) || (m.r && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.r) || (m.q && m.r) || (m.p && m.s) || (m.q && m.s) || (m.p && m.v) ||
      (m.q && m.v) || (m.r && m.v) || (m.s && m.v) || (m.p && m.w) || (m.q && m.w) ||
      (m.v && m.w) || (m.p && m.x) || (m.q && m.x) || (m.r && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cbd =>
    ⟨m.u || (m.q && m.s && m.x) || (m.r && m.s && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.r && m.t && m.v && m.x) ||
      (m.p && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.q && m.t && m.w && m.x) ||
      (m.r && m.t && m.w && m.x) || (m.q && m.y) || (m.r && m.y) || (m.p && m.v && m.y) ||
      (m.p && m.w && m.y),
     (m.p && m.q && m.s) || (m.p && m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.q && m.s && m.v) || (m.r && m.s && m.v) || (m.s && m.w) || (m.p && m.q && m.x) ||
      (m.p && m.r && m.x) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) ||
      (m.r && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.w && m.x) || (m.q && m.w && m.x) ||
      (m.r && m.w && m.x) || (m.p && m.s && m.y) || (m.s && m.v && m.y) || (m.p && m.x && m.y) ||
      (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || m.r || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.w) || (m.v && m.w) ||
      (m.p && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .cdb =>
    ⟨m.u || (m.r && m.t) || (m.r && m.s && m.w) || (m.q && m.s && m.t && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.q && m.s && m.w && m.x) || (m.p && m.t && m.w && m.x) || (m.q && m.t && m.w && m.x) ||
      (m.q && m.t && m.y) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.p && m.s && m.w && m.y) ||
      (m.q && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     m.r || m.t || (m.p && m.s && m.v) || (m.q && m.s && m.v) || (m.p && m.w) || (m.s && m.w) ||
      (m.p && m.s && m.x) || (m.q && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.q && m.w && m.x) || (m.q && m.y) || (m.p && m.s && m.y) ||
      (m.p && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.s || m.v || m.w || m.x,
     m.q || (m.p && m.s) || (m.p && m.v) || (m.s && m.v) || (m.p && m.r && m.w) ||
      (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.s && m.x) || (m.v && m.x) ||
      (m.w && m.x) || m.y⟩
  | .dbc =>
    ⟨m.u || (m.p && m.r && m.t) || (m.r && m.w) || (m.q && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.r && m.v && m.x) || (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.r && m.v && m.y) || (m.p && m.s && m.v && m.y) ||
      (m.q && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     (m.p && m.r) || (m.q && m.r) || (m.q && m.s) || (m.r && m.s) || m.t || (m.p && m.s && m.v) ||
      (m.p && m.w) || (m.q && m.w) || (m.s && m.w) || (m.p && m.s && m.x) || (m.p && m.v && m.x) ||
      (m.q && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.s && m.y) || (m.p && m.v && m.y) ||
      (m.q && m.v && m.y) || (m.s && m.v && m.y),
     m.p || m.q || m.r || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.r && m.v) ||
      (m.s && m.v) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.r && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | .dcb =>
    ⟨m.u || (m.r && m.t) || (m.q && m.s && m.w) || (m.r && m.s && m.w) || (m.q && m.t && m.w) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.r && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.q && m.t && m.v && m.x) || (m.p && m.s && m.w && m.x) ||
      (m.p && m.t && m.w && m.x) || (m.p && m.s && m.v && m.y) || (m.q && m.s && m.v && m.y) ||
      (m.r && m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) || (m.q && m.t && m.v && m.y) ||
      (m.p && m.s && m.w && m.y) || (m.p && m.t && m.w && m.y),
     m.r || (m.q && m.s) || m.t || (m.p && m.s && m.v) || (m.p && m.w) || (m.q && m.w) ||
      (m.s && m.w) || (m.p && m.s && m.x) || (m.p && m.v && m.x) || (m.q && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.s && m.y) || (m.p && m.v && m.y) || (m.q && m.v && m.y) ||
      (m.s && m.v && m.y),
     m.p || m.q || m.s || m.v || m.w || m.x,
     (m.p && m.q) || (m.p && m.s) || (m.p && m.v) || (m.q && m.v) || (m.s && m.v) ||
      (m.p && m.r && m.w) || (m.p && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩

private theorem and_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x && y) → (x' && y') := by simp; grind
private theorem or_mono {x y x' y' : Bool} (a : x → x') (b : y → y') :
    (x || y) → (x' || y') := by simp; grind

set_option maxHeartbeats 2000000 in
theorem layer_mono (f : Order) {s t : Mask} (h : le s t) :
    sub (layer f s) (layer f t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := h
  cases f <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ (f : Order), ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f m).a → 4 ≤ count (ban f m)) ∧
    ((layer f m).b → 3 ≤ count (ban f m)) ∧
    ((layer f m).c → 1 ≤ count (ban f m)) ∧
    ((layer f m).d → 2 ≤ count (ban f m)) := by
  intro f
  cases f <;> decide +kernel

theorem layer_cap (f : Order) (s : Mask) :
    ((layer f s).a → 4 ≤ count (ban f s)) ∧
    ((layer f s).b → 3 ≤ count (ban f s)) ∧
    ((layer f s).c → 1 ≤ count (ban f s)) ∧
    ((layer f s).d → 2 ≤ count (ban f s)) :=
  cap_all f s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (f : Order) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f m k) + newCost (layer f (more f m k)) k ≤ count (layer f m)

/- Six kernel checks of 16,384 combinations of region and label bits. -/
private theorem point_bcd : pointwise .bcd := by
  unfold pointwise
  decide +kernel

private theorem point_bdc : pointwise .bdc := by
  unfold pointwise
  decide +kernel

private theorem point_cbd : pointwise .cbd := by
  unfold pointwise
  decide +kernel

private theorem point_cdb : pointwise .cdb := by
  unfold pointwise
  decide +kernel

private theorem point_dbc : pointwise .dbc := by
  unfold pointwise
  decide +kernel

private theorem point_dcb : pointwise .dcb := by
  unfold pointwise
  decide +kernel

theorem layer_point (f : Order) (s : Mask) (k : Out) :
    count (parents f s k) + newCost (layer f (more f s k)) k ≤ count (layer f s) := by
  have all : pointwise f := by
    cases f
    · exact point_bcd
    · exact point_bdc
    · exact point_cbd
    · exact point_cdb
    · exact point_dbc
    · exact point_dcb
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Side
