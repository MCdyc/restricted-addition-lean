import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Turn
open Pair Grouped

structure Mask where
  p : Bool
  q : Bool
  r : Bool
  u : Bool
  s : Bool
  t : Bool
  v : Bool
  w : Bool
  x : Bool
  y : Bool

structure Out where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def le (m n : Mask) : Prop :=
  (m.p → n.p) ∧ (m.q → n.q) ∧ (m.r → n.r) ∧ (m.u → n.u) ∧ (m.s → n.s) ∧
  (m.t → n.t) ∧ (m.v → n.v) ∧ (m.w → n.w) ∧ (m.x → n.x) ∧ (m.y → n.y)

def sub (m n : Out) : Prop := (m.a → n.a) ∧ (m.b → n.b) ∧ (m.c → n.c) ∧ (m.d → n.d)

/-- D contacts P, and C contacts D. The switches indicate AB before AC,
BC before BD, and the C contact landing in X instead of Y. -/
def need (f g h : Bool) (m : Mask) (k : Out) : Mask :=
  let x := k.d && (m.p || (k.a && k.b && k.c))
  ⟨k.a && k.b && k.c, k.a && (if f then k.c else k.b), k.a,
    k.b && k.c && k.d, k.b && (if g then k.d else k.c), k.b,
    k.c && (if h then m.x || x else m.y || k.d), k.c, x, k.d⟩

def more (f g h : Bool) (m : Mask) (k : Out) : Mask :=
  let n := need f g h m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (f g h : Bool) (m : Mask) (k : Out) : Out :=
  let n := need f g h m k
  ⟨(m.p && n.p) || (m.q && n.q) || (m.r && n.r),
   (m.u && n.u) || (m.s && n.s) || (m.t && n.t),
   (m.v && n.v) || (m.w && n.w), (m.x && n.x) || (m.y && n.y)⟩

def ban (f g _h : Bool) (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || m.y,
   (f && m.q) || m.r || m.u || m.s || m.t,
   (!f && m.q) || m.r || (g && m.s) || m.t || m.v || m.w,
   m.q || m.r || (!g && m.s) || m.t || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (f g h : Bool) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents f g h (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents f g h (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents f g h (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents f g h (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more f g h (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban f g h (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban f g h (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban f g h (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban f g h (S i)).d → (d,i) ∉ es

end RA.Turn
