import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Cross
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

/-- The flags order AB against AD and the virtual CA against CD. -/
def need (f g : Bool) (m : Mask) (k : Out) : Mask :=
  let a := if f then m.p || (k.a && k.b && k.d) else m.p || m.q || (k.a && k.b)
  ⟨k.a && k.b && k.d, k.a && (if f then k.d else k.b), k.a,
    k.b && k.c, k.b, k.c && k.d && a, k.c && (if g then k.d else a), k.c,
    k.d && (m.u || (k.b && k.c)), k.d⟩

def more (f g : Bool) (m : Mask) (k : Out) : Mask :=
  let n := need f g m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (f g : Bool) (m : Mask) (k : Out) : Out :=
  let n := need f g m k
  ⟨(m.p && n.p) || (m.q && n.q) || (m.r && n.r), (m.u && n.u) || (m.s && n.s),
   (m.t && n.t) || (m.v && n.v) || (m.w && n.w), (m.x && n.x) || (m.y && n.y)⟩

def ban (f g : Bool) (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || (g && m.v) || m.w,
   (f && m.q) || m.r || m.u || m.s || m.y,
   (f && m.q) || m.r || m.s || m.t || m.v || m.w,
   (!f && m.q) || m.r || m.s || (!g && m.v) || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (f g : Bool) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents f g (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents f g (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents f g (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents f g (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more f g (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban f g (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban f g (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban f g (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban f g (S i)).d → (d,i) ∉ es

end RA.Cross
