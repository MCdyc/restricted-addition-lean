import RestrictedAddition.SideDefs

namespace RA.Mirror
open Pair Grouped
open Side (Order)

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

def need (f : Order) (z : Bool) (m : Mask) (k : Out) : Mask :=
  let d := if z then m.x || (k.b && k.d) else m.y || k.d
  let q := match f with
    | .bcd | .bdc => k.a && k.c && d
    | .cbd | .cdb => k.a && k.b && d
    | .dbc | .dcb => k.a && k.b && k.c
  let r := match f with
    | .bcd | .cbd => k.a && d
    | .bdc | .dbc => k.a && k.c
    | .cdb | .dcb => k.a && k.b
  ⟨k.a && k.b && k.c && d, q, r, k.a, k.b && k.c, k.b,
    k.c && (m.x || (k.b && k.d)), k.c, k.b && k.d, k.d⟩

def more (f : Order) (z : Bool) (m : Mask) (k : Out) : Mask :=
  let n := need f z m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (f : Order) (z : Bool) (m : Mask) (k : Out) : Out :=
  let n := need f z m k
  ⟨(m.p && n.p) || (m.q && n.q) || (m.r && n.r) || (m.u && n.u),
   (m.s && n.s) || (m.t && n.t), (m.v && n.v) || (m.w && n.w),
   (m.x && n.x) || (m.y && n.y)⟩

def ban (f : Order) (_z : Bool) (m : Mask) : Out :=
  let b := match f with
    | .bcd | .bdc => m.q || m.r
    | .cbd | .dbc => m.r
    | .cdb | .dcb => false
  let c := match f with
    | .cbd | .cdb => m.q || m.r
    | .bcd | .dcb => m.r
    | .bdc | .dbc => false
  let d := match f with
    | .dbc | .dcb => m.q || m.r
    | .bdc | .cdb => m.r
    | .bcd | .cbd => false
  ⟨m.p || m.q || m.r || m.u,
   b || m.u || m.s || m.t || m.y,
   c || m.u || m.t || m.v || m.w || m.y,
   d || m.u || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (f : Order) (z : Bool) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents f z (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents f z (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents f z (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents f z (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more f z (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban f z (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban f z (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban f z (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban f z (S i)).d → (d,i) ∉ es

end RA.Mirror
