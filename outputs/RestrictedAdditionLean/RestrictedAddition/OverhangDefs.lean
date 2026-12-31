import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Overhang
open Pair Grouped

inductive Mode where
  | ac | ad | back
  deriving DecidableEq, Repr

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

def need (m : Mode) (g : Bool) (s : Mask) (k : Out) : Mask :=
  let abc := k.a && k.b && k.c
  let throughQ := k.d && (s.q || (k.a && k.c))
  let throughX := s.x || (decide (m = .back) && s.j) || throughQ
  let extra := match m with
    | .ac => s.v || (k.c && k.d)
    | .ad => s.x || k.d
    | .back => true
  ⟨abc && extra, k.a && k.c, k.a,
   k.b && k.c && throughX, k.b && (if g then throughX else k.c), k.b,
   k.c && k.d && (decide (m ≠ .back) || s.p || abc), k.c,
   throughQ && (decide (m ≠ .back) || s.p || abc), k.d,
   (if m = .back then throughQ else abc), decide (m = .back) && k.c && k.d⟩

def more (m : Mode) (g : Bool) (s : Mask) (k : Out) : Mask :=
  let n := need m g s k
  ⟨s.p || n.p, s.q || n.q, s.r || n.r, s.u || n.u, s.s || n.s, s.t || n.t,
   s.v || n.v, s.w || n.w, s.x || n.x, s.y || n.y, s.j || n.j, s.k || n.k⟩

def parents (m : Mode) (g : Bool) (s : Mask) (k : Out) : Out :=
  let n := need m g s k
  ⟨(s.p && n.p) || (s.q && n.q) || (s.r && n.r) || (decide (m ≠ .back) && s.j && n.j),
   (s.u && n.u) || (s.s && n.s) || (s.t && n.t),
   (s.v && n.v) || (s.w && n.w) || (s.k && n.k),
   (s.x && n.x) || (s.y && n.y) || (decide (m = .back) && s.j && n.j)⟩

def ban (m : Mode) (g : Bool) (s : Mask) : Out :=
  ⟨s.p || s.q || s.r || s.y || s.j || (decide (m = .back) && s.k),
   s.q || s.r || s.u || s.s || s.t || s.y,
   s.r || (g && s.s) || s.t || s.v || s.w || (decide (m = .ac) && s.j) ||
     (decide (m = .back) && s.k),
   s.r || (!g && s.s) || s.t || s.w || s.x || s.y || (decide (m ≠ .ac) && s.j)⟩

structure Slot where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def caps : Mode → Slot
  | .back => ⟨0,2,3,1⟩
  | _ => ⟨0,1,3,2⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (m : Mode) (g : Bool) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents m g (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents m g (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents m g (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents m g (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more m g (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban m g (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban m g (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban m g (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban m g (S i)).d → (d,i) ∉ es

end RA.Overhang
