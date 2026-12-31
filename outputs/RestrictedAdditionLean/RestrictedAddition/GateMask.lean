import RestrictedAddition.GateCarry

namespace RA.Gate
open Pair Grouped
open Tour (Mask Out known le slot)

structure Mode where
  first : Bool
  ba : Bool
  ca : Bool
  cb : Bool
  early : Bool

def capA (m : Mode) := m.ba.toNat + m.ca.toNat
def capB (m : Mode) := 1 + m.cb.toNat

def sendsC (s : Mask) (k : Out) := k.z || s.w
def sendsB (m : Mode) (s : Mask) (k : Out) :=
  if m.early then s.u || (k.y && sendsC s k) else k.y || s.v
def earlyP (m : Mode) (s : Mask) (k : Out) :=
  k.x && sendsB m s k && sendsC s k
def earlyQ (m : Mode) (s : Mask) (k : Out) :=
  k.x && (if m.first then sendsC s k else sendsB m s k)

def more (m : Mode) (s : Mask) (k : Out) : Mask :=
  ⟨s.p || earlyP m s k, s.q || earlyQ m s k, s.r || k.x,
    s.u || (k.y && sendsC s k), s.v || k.y, s.w || k.z⟩
def pa (m : Mode) (s : Mask) (k : Out) :=
  (s.p && earlyP m s k) || (s.q && earlyQ m s k) || (s.r && k.x)
def pb (s : Mask) (k : Out) := (s.u && k.y && sendsC s k) || (s.v && k.y)
def pc (s : Mask) (k : Out) : Bool := s.w && k.z

def missA (s : Mask) : Bool := s.p || s.q || s.r
def missB (m : Mode) (s : Mask) : Bool :=
  s.u || s.v || (!m.ba && (s.r || (m.first && s.q)))
def missC (m : Mode) (s : Mask) : Bool :=
  s.w || (!m.cb && s.v) || (!m.ca && s.r) ||
    (!m.first && s.q && (!m.ca || (!m.early && !m.ba && !m.cb)))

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

end RA.Gate
