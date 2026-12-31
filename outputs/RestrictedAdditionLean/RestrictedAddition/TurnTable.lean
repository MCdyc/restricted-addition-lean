import RestrictedAddition.TurnDefs

namespace RA.Turn

/-- Positive formulas for the four layers in coordinate order a,b,c,d.
The four capacities are 0, 1, 3, 2. -/
def layer (f g h : Bool) (m : Mask) : Out :=
  match f, g, h with
  | false, false, false =>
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
  | false, false, true =>
    ⟨m.r || (m.q && m.t) || (m.q && m.u && m.w) || (m.p && m.s && m.w) || (m.q && m.s && m.w) ||
      (m.p && m.t && m.w) || (m.p && m.u && m.v && m.x) || (m.q && m.u && m.v && m.x) ||
      (m.p && m.s && m.v && m.x) || (m.q && m.s && m.v && m.x) || (m.p && m.t && m.v && m.x) ||
      (m.p && m.u && m.w && m.x) || (m.u && m.v && m.y) || (m.s && m.v && m.y) ||
      (m.p && m.t && m.v && m.y) || (m.p && m.u && m.w && m.y) || (m.t && m.v && m.w && m.y) ||
      (m.t && m.v && m.x && m.y) || (m.u && m.w && m.x && m.y) || (m.s && m.w && m.x && m.y) ||
      (m.t && m.w && m.x && m.y),
     m.q || (m.p && m.s) || m.t || (m.p && m.u && m.v) || (m.p && m.w) || (m.u && m.w) ||
      (m.s && m.w) || (m.p && m.u && m.x) || (m.p && m.v && m.x) || (m.u && m.v && m.x) ||
      (m.s && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) ||
      (m.r && m.u && m.v && m.y) || (m.r && m.s && m.v && m.y) || (m.v && m.w && m.y) ||
      (m.u && m.x && m.y) || (m.s && m.x && m.y) || (m.v && m.x && m.y) || (m.w && m.x && m.y),
     m.p || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.u && m.v) || (m.s && m.v) ||
      (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.u && m.x) || (m.s && m.x) ||
      (m.v && m.x) || (m.w && m.x) || m.y⟩
  | false, true, false =>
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
  | false, true, true =>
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
  | true, false, false =>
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
  | true, false, true =>
    ⟨m.r || (m.q && m.u && m.t) || (m.q && m.w) || (m.p && m.s && m.w) || (m.p && m.t && m.w) ||
      (m.q && m.v && m.x) || (m.p && m.u && m.v && m.x) || (m.p && m.s && m.v && m.x) ||
      (m.p && m.t && m.v && m.x) || (m.p && m.u && m.w && m.x) || (m.q && m.v && m.y) ||
      (m.u && m.v && m.y) || (m.s && m.v && m.y) || (m.p && m.t && m.v && m.y) ||
      (m.p && m.u && m.w && m.y) || (m.t && m.v && m.w && m.y) || (m.t && m.v && m.x && m.y) ||
      (m.u && m.w && m.x && m.y) || (m.s && m.w && m.x && m.y) || (m.t && m.w && m.x && m.y),
     (m.p && m.q) || (m.q && m.u) || (m.p && m.s) || (m.q && m.s) || m.t || (m.p && m.u && m.v) ||
      (m.p && m.w) || (m.u && m.w) || (m.s && m.w) || (m.p && m.u && m.x) || (m.p && m.v && m.x) ||
      (m.u && m.v && m.x) || (m.s && m.v && m.x) || (m.p && m.u && m.y) || (m.p && m.v && m.y) ||
      (m.r && m.u && m.v && m.y) || (m.r && m.s && m.v && m.y) || (m.v && m.w && m.y) ||
      (m.q && m.x && m.y) || (m.u && m.x && m.y) || (m.s && m.x && m.y) || (m.v && m.x && m.y) ||
      (m.w && m.x && m.y),
     m.p || m.q || m.u || m.s || m.v || m.w || m.x,
     (m.p && m.u) || (m.u && m.s) || (m.p && m.v) || (m.q && m.v) || (m.u && m.v) ||
      (m.s && m.v) || (m.u && m.t && m.w) || (m.v && m.w) || (m.p && m.x) || (m.q && m.x) ||
      (m.u && m.x) || (m.s && m.x) || (m.v && m.x) || (m.w && m.x) || m.y⟩
  | true, true, false =>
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
  | true, true, true =>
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

set_option maxHeartbeats 4000000 in
theorem layer_mono (f g h : Bool) {s t : Mask} (inc : le s t) :
    sub (layer f g h s) (layer f g h t) := by
  obtain ⟨p,q,r,u,a,b,v,w,x,y⟩ := inc
  cases f <;> cases g <;> cases h <;> simp only [sub,layer] <;>
    repeat' first | apply And.intro | apply or_mono | apply and_mono | assumption

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

private theorem cap_all : ∀ f g h p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f g h m).a → 4 ≤ count (ban f g h m)) ∧
    ((layer f g h m).b → 3 ≤ count (ban f g h m)) ∧
    ((layer f g h m).c → 1 ≤ count (ban f g h m)) ∧
    ((layer f g h m).d → 2 ≤ count (ban f g h m)) := by
  decide +kernel

theorem layer_cap (f g h : Bool) (s : Mask) :
    ((layer f g h s).a → 4 ≤ count (ban f g h s)) ∧
    ((layer f g h s).b → 3 ≤ count (ban f g h s)) ∧
    ((layer f g h s).c → 1 ≤ count (ban f g h s)) ∧
    ((layer f g h s).d → 2 ≤ count (ban f g h s)) :=
  cap_all f g h s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def pointwise (f g h : Bool) : Prop :=
  ∀ p q r u s t v w x y a b c d : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    let k : Out := ⟨a,b,c,d⟩
    count (parents f g h m k) + newCost (layer f g h (more f g h m k)) k ≤ count (layer f g h m)

/- Each branch checks all 16,384 combinations of region and label bits. -/
private theorem point000 : pointwise false false false := by
  unfold pointwise
  decide +kernel

private theorem point001 : pointwise false false true := by
  unfold pointwise
  decide +kernel

private theorem point010 : pointwise false true false := by
  unfold pointwise
  decide +kernel

private theorem point011 : pointwise false true true := by
  unfold pointwise
  decide +kernel

private theorem point100 : pointwise true false false := by
  unfold pointwise
  decide +kernel

private theorem point101 : pointwise true false true := by
  unfold pointwise
  decide +kernel

private theorem point110 : pointwise true true false := by
  unfold pointwise
  decide +kernel

private theorem point111 : pointwise true true true := by
  unfold pointwise
  decide +kernel

theorem layer_point (f g h : Bool) (s : Mask) (k : Out) :
    count (parents f g h s k) + newCost (layer f g h (more f g h s k)) k ≤ count (layer f g h s) := by
  have all : pointwise f g h := by
    cases f <;> cases g <;> cases h
    · exact point000
    · exact point001
    · exact point010
    · exact point011
    · exact point100
    · exact point101
    · exact point110
    · exact point111
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

end RA.Turn
