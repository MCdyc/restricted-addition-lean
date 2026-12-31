import RestrictedAddition.QuadPay
import RestrictedAddition.QuadOrder

namespace RA.Tail
open Pair Grouped

/-- The cuts for the two missing pairs BD and CD. In the first two
cases g says BC precedes BD. In bow, z marks the first D cone. -/
inductive Mode where
  | dagger (g : Bool)
  | bow (g z : Bool)
  | low
  | high
  deriving DecidableEq, Repr

structure Slot where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def caps : Mode → Slot
  | .dagger _ => ⟨3,1,2,0⟩
  | .bow _ _ | .low => ⟨2,1,3,0⟩
  | .high => ⟨1,3,2,0⟩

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

def need (mode : Mode) (f : Bool) (m : Mask) (k : Out) : Mask :=
  let p := k.a && k.b && k.c
  let q := k.a && (if f then k.c else k.b)
  let da := k.d && k.a
  match mode with
  | .dagger g =>
    let d := m.x || da
    ⟨p,q,k.a,k.b && k.c && d,k.b && (if g then d else k.c),k.b,
     k.c && d,k.c,da,k.d⟩
  | .bow g z =>
    let w := da && (m.v || k.c)
    let d := if z then m.w || w else m.x || da
    ⟨p,q,k.a,k.b && k.c && d,k.b && (if g then d else k.c),k.b,k.c,w,da,k.d⟩
  | .low =>
    ⟨p,q,k.a,k.b && k.c,k.b,k.c && (m.w || m.x || da),k.c,
     da && (m.u || (k.b && k.c)),da,k.d⟩
  | .high =>
    let w := da && (m.s || k.b)
    ⟨p,q,k.a,k.b && k.c,k.b,k.c && (m.w || w),k.c,w,da,k.d⟩

def more (mode : Mode) (f : Bool) (m : Mask) (k : Out) : Mask :=
  let n := need mode f m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (mode : Mode) (f : Bool) (m : Mask) (k : Out) : Out :=
  let n := need mode f m k
  let a := (m.p && n.p) || (m.q && n.q) || (m.r && n.r)
  let b := (m.u && n.u) || (m.s && n.s)
  let d := (m.x && n.x) || (m.y && n.y)
  match mode with
  | .dagger _ => ⟨a,b || (m.t && n.t),(m.v && n.v) || (m.w && n.w),d⟩
  | .bow _ _ => ⟨a,b || (m.t && n.t),m.v && n.v,(m.w && n.w) || d⟩
  | .low | .high => ⟨a,b,(m.t && n.t) || (m.v && n.v),(m.w && n.w) || d⟩

def ban (mode : Mode) (f : Bool) (m : Mask) : Out :=
  let a := m.p || m.q || m.r || m.y
  let b := (f && m.q) || m.r || m.u || m.s || m.y
  let c := (!f && m.q) || m.r || m.v || m.y
  match mode with
  | .dagger g => ⟨a,b || m.t,c || (g && m.s) || m.t || m.w,
      (!g && m.s) || m.t || m.w || m.x || m.y⟩
  | .bow g _ => ⟨a,b || m.t,c || (g && m.s) || m.t || m.x,
      (!g && m.s) || m.t || m.w || m.x || m.y⟩
  | .low => ⟨a,b || m.x,c || m.s || m.t,m.s || m.v || m.w || m.x || m.y⟩
  | .high => ⟨a,b || m.x,c || m.s || m.t || m.x,m.v || m.w || m.x || m.y⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (mode : Mode) (f : Bool) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents mode f (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents mode f (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents mode f (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents mode f (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more mode f (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban mode f (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban mode f (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban mode f (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban mode f (S i)).d → (d,i) ∉ es

end RA.Tail
