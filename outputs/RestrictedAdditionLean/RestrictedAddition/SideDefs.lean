import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Side
open Pair Grouped

/-- Chronological order of the three sends from A. -/
inductive Order where
  | bcd | bdc | cbd | cdb | dbc | dcb
  deriving DecidableEq, Repr

def Order.first (f : Order) (b c d : Nat) : Nat :=
  match f with
  | .bcd => b
  | .bdc => b
  | .cbd => c
  | .cdb => c
  | .dbc => d
  | .dcb => d

def Order.second (f : Order) (b c d : Nat) : Nat :=
  match f with
  | .bcd => c
  | .bdc => d
  | .cbd => b
  | .cdb => d
  | .dbc => b
  | .dcb => c

def Order.third (f : Order) (b c d : Nat) : Nat :=
  match f with
  | .bcd => d
  | .bdc => c
  | .cbd => d
  | .cdb => b
  | .dbc => c
  | .dcb => b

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

def need (f : Order) (m : Mask) (k : Out) : Mask :=
  let q := match f with
    | .bcd | .bdc => k.a && k.c && k.d
    | .cbd | .cdb => k.a && k.b && k.d
    | .dbc | .dcb => k.a && k.b && k.c
  let r := match f with
    | .bcd | .cbd => k.a && k.d
    | .bdc | .dbc => k.a && k.c
    | .cdb | .dcb => k.a && k.b
  ⟨k.a && k.b && k.c && k.d, q, r, k.a, k.b && k.c, k.b, k.c && k.d, k.c,
    k.d && (m.s || (k.b && k.c)), k.d⟩

def more (f : Order) (m : Mask) (k : Out) : Mask :=
  let n := need f m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (f : Order) (m : Mask) (k : Out) : Out :=
  let n := need f m k
  ⟨(m.p && n.p) || (m.q && n.q) || (m.r && n.r) || (m.u && n.u),
   (m.s && n.s) || (m.t && n.t), (m.v && n.v) || (m.w && n.w),
   (m.x && n.x) || (m.y && n.y)⟩

def ban (f : Order) (m : Mask) : Out :=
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
   c || m.u || m.t || m.v || m.w,
   d || m.u || m.t || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (f : Order) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents f (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents f (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents f (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents f (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more f (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban f (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban f (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban f (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban f (S i)).d → (d,i) ∉ es

end RA.Side
