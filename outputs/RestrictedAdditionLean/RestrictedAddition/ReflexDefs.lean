import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Reflex
open Pair Grouped

inductive Target where
  | p | q | r
  deriving DecidableEq, Repr

def mid (f h : Bool) (j : Target) : Bool :=
  h && (j == .p || (f && j == .q))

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

def need (f h : Bool) (j : Target) (m : Mask) (k : Out) : Mask :=
  let a := match j with
    | .p => m.p || (k.a && k.b && k.c)
    | .q => m.q || (k.a && (if f then k.c else k.b))
    | .r => m.r || k.a
  let d := if mid f h j then m.w || m.x || (k.b && k.d) else m.w || (k.b && k.d && a)
  ⟨k.a && k.b && k.c, k.a && (if f then k.c else k.b), k.a, k.b && k.c, k.b,
    k.c && d, k.c, k.b && k.d && a, k.d && (if h then k.b else a), k.d⟩

def more (f h : Bool) (j : Target) (m : Mask) (k : Out) : Mask :=
  let n := need f h j m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (f h : Bool) (j : Target) (m : Mask) (k : Out) : Out :=
  let n := need f h j m k
  ⟨(m.p && n.p) || (m.q && n.q) || (m.r && n.r),
   (m.u && n.u) || (m.s && n.s), (m.t && n.t) || (m.v && n.v),
   (m.w && n.w) || (m.x && n.x) || (m.y && n.y)⟩

def ban (f h : Bool) (j : Target) (m : Mask) : Out :=
  ⟨m.p || m.q || m.r || (h && m.x) || m.y,
   (f && m.q) || m.r || m.u || m.s || (!h && m.x) || m.y,
   (!f && m.q) || m.r || m.s || m.t || m.v || (!(mid f h j) && m.x) || m.y,
   m.v || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (f h : Bool) (j : Target) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents f h j (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents f h j (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents f h j (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents f h j (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ l ∈ L, (i,l) ∈ es → le (S l) (more f h j (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban f h j (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban f h j (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban f h j (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban f h j (S i)).d → (d,i) ∉ es

end RA.Reflex
