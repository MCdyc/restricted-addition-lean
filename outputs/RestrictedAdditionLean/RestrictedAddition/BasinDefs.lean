import RestrictedAddition.BasinFlags

namespace RA.Basin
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

def arrives (f : Bool) (j : Target) (x y z u a v : Bool) : Bool :=
  match j with
  | .first => x || (u && a && v)
  | .middle => y || (u && (if f then v else a))
  | .last => z || u

def need (f g h : Bool) (cd db : Target) (m : Mask) (k : Out) : Mask :=
  let wb := arrives f db m.q m.r m.u k.b k.a k.c
  let wd := arrives h cd m.w m.x m.y k.d k.a wb
  ⟨k.a, k.b && k.a && k.c, k.b && (if f then k.c else k.a), k.b,
    k.c && k.a && wd, k.c && (if g then wd else k.a), k.c,
    k.d && k.a && wb, k.d && (if h then wb else k.a), k.d⟩

def more (f g h : Bool) (cd db : Target) (m : Mask) (k : Out) : Mask :=
  let n := need f g h cd db m k
  ⟨m.p || n.p, m.q || n.q, m.r || n.r, m.u || n.u, m.s || n.s, m.t || n.t,
   m.v || n.v, m.w || n.w, m.x || n.x, m.y || n.y⟩

def parents (f g h : Bool) (cd db : Target) (m : Mask) (k : Out) : Out :=
  let n := need f g h cd db m k
  ⟨m.p && n.p, (m.q && n.q) || (m.r && n.r) || (m.u && n.u),
   (m.s && n.s) || (m.t && n.t) || (m.v && n.v),
   (m.w && n.w) || (m.x && n.x) || (m.y && n.y)⟩

def ban (f g h : Bool) (_cd db : Target) (m : Mask) : Out :=
  let tb := (!f && m.r) || m.u
  let tc := (!g && m.t) || m.v
  let td := (!h && m.x) || m.y
  ⟨m.p || ((f && m.r) || m.u) || ((g && m.t) || m.v) || ((h && m.x) || m.y),
   (m.q || m.r || m.u) || td,
   (m.s || m.t || m.v) || tb || (!early f db && td),
   (m.w || m.x || m.y) || tc || (early f db && tb)⟩

def known (es : History) (a b c d i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es,reaches i d es⟩

def count (o : Out) := o.a.toNat + o.b.toNat + o.c.toNat + o.d.toNat
def newCost (x k : Out) : Nat :=
  count ⟨x.a && !k.a,x.b && !k.b,x.c && !k.c,x.d && !k.d⟩

structure Certificate (es : History) (L : List Nat) (a b c d : Nat)
    (f g h : Bool) (cd db : Target) (S : Nat → Mask) : Prop where
  pa : ∀ i ∈ L, Parents es a i → (parents f g h cd db (S i) (known es a b c d i)).a
  pb : ∀ i ∈ L, Parents es b i → (parents f g h cd db (S i) (known es a b c d i)).b
  pc : ∀ i ∈ L, Parents es c i → (parents f g h cd db (S i) (known es a b c d i)).c
  pd : ∀ i ∈ L, Parents es d i → (parents f g h cd db (S i) (known es a b c d i)).d
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more f g h cd db (S i) (known es a b c d i))
  ma : ∀ i ∈ L, (ban f g h cd db (S i)).a → (a,i) ∉ es
  mb : ∀ i ∈ L, (ban f g h cd db (S i)).b → (b,i) ∉ es
  mc : ∀ i ∈ L, (ban f g h cd db (S i)).c → (c,i) ∉ es
  md : ∀ i ∈ L, (ban f g h cd db (S i)).d → (d,i) ∉ es

end RA.Basin
