import RestrictedAddition.TriCount
import RestrictedAddition.TriBudget
import RestrictedAddition.TriCharge

namespace RA.Tour
open RA.Pair RA.Grouped

structure Mode where
  first : Bool
  ba : Bool
  ca : Bool
  cb : Bool

structure Mask where
  p : Bool
  q : Bool
  r : Bool
  u : Bool
  v : Bool
  w : Bool

structure Out where
  x : Bool
  y : Bool
  z : Bool

def le (s t : Mask) : Prop :=
  (s.p → t.p) ∧ (s.q → t.q) ∧ (s.r → t.r) ∧
  (s.u → t.u) ∧ (s.v → t.v) ∧ (s.w → t.w)

def capA (m : Mode) := m.ba.toNat + m.ca.toNat
def capB (m : Mode) := 1 + m.cb.toNat

def known (es : History) (a b c : Nat) (i : Nat) : Out :=
  ⟨reaches i a es,reaches i b es,reaches i c es⟩

def more (m : Mode) (s : Mask) (k : Out) : Mask :=
  ⟨s.p || (k.x && k.y && k.z), s.q || (k.x && (if m.first then k.z else k.y)),
   s.r || k.x, s.u || (k.y && k.z), s.v || k.y, s.w || k.z⟩

def pa (m : Mode) (s : Mask) (k : Out) : Bool :=
  (s.p && k.x && k.y && k.z) || (s.q && k.x && (if m.first then k.z else k.y)) || (s.r && k.x)
def pb (s : Mask) (k : Out) : Bool := (s.u && k.y && k.z) || (s.v && k.y)
def pc (s : Mask) (k : Out) : Bool := s.w && k.z

def missA (s : Mask) : Bool := s.p || s.q || s.r
def missB (m : Mode) (s : Mask) : Bool :=
  s.u || s.v || (!m.ba && (s.r || (m.first && s.q)))
def missC (m : Mode) (s : Mask) : Bool :=
  s.w || (!m.cb && s.v) || (!m.ca && s.r) ||
    (!m.first && s.q && !(m.ca && m.cb))

def free (m : Mode) (s : Mask) :=
  (missA s).toNat + (missB m s).toNat + (missC m s).toNat

structure Certificate (es : History) (L : List Nat) (a b c : Nat)
    (m : Mode) (S : Nat → Mask) : Prop where
  left : ∀ i ∈ L, Parents es a i → pa m (S i) (known es a b c i)
  mid : ∀ i ∈ L, Parents es b i → pb (S i) (known es a b c i)
  right : ∀ i ∈ L, Parents es c i → pc (S i) (known es a b c i)
  edge : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → le (S j) (more m (S i) (known es a b c i))
  ma : ∀ i ∈ L, missA (S i) → (a,i) ∉ es
  mb : ∀ i ∈ L, missB m (S i) → (b,i) ∉ es
  mc : ∀ i ∈ L, missC m (S i) → (c,i) ∉ es
  facts : m.ba = reaches b a es ∧ m.ca = reaches c a es ∧ m.cb = reaches c b es

end RA.Tour
