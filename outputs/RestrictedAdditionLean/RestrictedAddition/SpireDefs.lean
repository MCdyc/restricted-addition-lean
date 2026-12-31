import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Spire
open Pair Grouped

/-- The suffix 0 or 1 distinguishes the order of AB and AC.
The targets in abQ, ac and ca are in the middle cone of A. -/
inductive Mode where
  | abP0 | abP1 | abQ | ba0 | ba1 | ac | ca
  deriving DecidableEq, Repr

def ab : Mode → Bool
  | .abP0 | .abP1 | .abQ => true
  | _ => false

def first : Mode → Bool
  | .abP0 | .ba0 => false
  | _ => true

def toQ : Mode → Bool
  | .abQ | .ac | .ca => true
  | _ => false

structure Slot where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def caps : Mode → Slot
  | .abP0 | .abP1 | .abQ | .ca => ⟨0,2,3,1⟩
  | .ba0 | .ba1 | .ac => ⟨0,1,3,2⟩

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
  j : Bool
  k : Bool

structure Out where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def le (m n : Mask) : Prop :=
  (m.p → n.p) ∧ (m.q → n.q) ∧ (m.r → n.r) ∧ (m.u → n.u) ∧ (m.s → n.s) ∧
  (m.t → n.t) ∧ (m.v → n.v) ∧ (m.w → n.w) ∧ (m.x → n.x) ∧ (m.y → n.y) ∧
  (m.j → n.j) ∧ (m.k → n.k)

def sub (m n : Out) : Prop := (m.a → n.a) ∧ (m.b → n.b) ∧ (m.c → n.c) ∧ (m.d → n.d)

def need (mode : Mode) (h : Bool) (m : Mask) (k : Out) : Mask :=
  let abc := k.a && k.b && k.c
  let bc := k.b && k.c
  let cd := k.c && k.d
  let a := if toQ mode then m.q || (k.a && k.c) else m.p || abc
  let b := if ab mode then m.u || bc else m.u || m.j || bc
  let p := if mode == .ac then abc && (m.t || cd) else abc
  let u := if ab mode then bc else bc && (m.t || ((mode == .ca) && m.k) || cd)
  let t := if ab mode then cd && (m.u || k.b)
    else if mode == .ca then cd && (m.p || abc) else cd
  ⟨p, k.a && (if first mode then k.c else k.b), k.a, u, k.b, t, k.c,
   k.d && a && b, k.d && (if h then b else a), k.d,
   if ab mode then cd else bc,
   if mode == .ac then abc else if mode == .ca then cd else false⟩

def more (mode : Mode) (h : Bool) (m : Mask) (k : Out) : Mask :=
  let n := need mode h m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y, m.j || n.j, m.k || n.k⟩

def parents (mode : Mode) (h : Bool) (m : Mask) (k : Out) : Out :=
  let n := need mode h m k
  ⟨(m.p && n.p) || (m.q && n.q) || (m.r && n.r) || ((mode == .ac) && m.k && n.k),
   (m.u && n.u) || (m.s && n.s) || (!(ab mode) && m.j && n.j),
   (m.t && n.t) || (m.v && n.v) || (ab mode && m.j && n.j) || ((mode == .ca) && m.k && n.k),
   (m.w && n.w) || (m.x && n.x) || (m.y && n.y)⟩

def ban (mode : Mode) (h : Bool) (m : Mask) : Out :=
  let extra := ((mode == .ac) || (mode == .ca)) && m.k
  ⟨m.p || m.q || m.r || (h && m.x) || m.y || extra,
   (first mode && m.q) || m.r || m.u || m.s || (!h && m.x) || m.y || m.j,
   (!(first mode) && m.q) || m.r || m.s || m.t || m.v || m.j || extra,
   (!(toQ mode) && m.q) || m.r || m.s || m.v || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (mode : Mode) (h : Bool) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents mode h (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents mode h (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents mode h (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents mode h (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more mode h (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban mode h (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban mode h (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban mode h (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban mode h (S i)).d → (d,i) ∉ es

end RA.Spire
