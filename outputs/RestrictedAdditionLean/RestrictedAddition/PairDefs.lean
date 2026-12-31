import RestrictedAddition.MultiCut
namespace RA.Pair
abbrev Pred := Nat → Prop
noncomputable def num (L : List Nat) (P : Pred) : Nat := by
  classical
  exact (L.filter fun i => decide (P i)).length
def edge (es : History) (a b : Nat) : Nat := if (a,b) ∈ es then 1 else 0
structure Base (es : History) (L : List Nat) (a b : Nat) : Prop where
  hi : inside (a::b::L) es
  hf : fresh es
  nd : (a::b::L).Nodup
  ho : L.Pairwise (fun x y => (y,x) ∉ es)
  hc : CleanRows es L
/-- The local temporal arguments need no restriction on other vertices. -/
structure Loose (es : History) (L : List Nat) (a b : Nat) : Prop where
  hi : ∀ e ∈ es, e.1 ≠ e.2
  hf : fresh es
  nd : (a::b::L).Nodup
  ho : L.Pairwise (fun x y => (y,x) ∉ es)
  hc : CleanRows es L

theorem Base.loose {es : History} {L : List Nat} {a b : Nat} (h : Base es L a b) :
    Loose es L a b := ⟨fun e he => (h.hi e he).2.2,h.hf,h.nd,h.ho,h.hc⟩

def Ext (L : List Nat) (es : History) (S : Pred) (x : Nat) : Prop :=
  ¬ S x ∧ ∃ y ∈ L, S y ∧ (x,y) ∈ es
def NoSend (L : List Nat) (es : History) (v : Nat) (S : Pred) : Prop :=
  ∀ y ∈ L, S y → (v,y) ∉ es
def Parents (es : History) (a : Nat) : Pred := fun x => (x,a) ∈ es
def Knows (es : History) (a : Nat) : Pred := fun x => path x a es
structure Cut (es : History) (L : List Nat) (a b : Nat) (P Q U E D : Pred) : Prop where
  rev : (b,a) ∉ es
  partition : ∀ i ∈ L, (Parents es a i ↔ E i ∨ D i) ∧ ¬ (E i ∧ D i)
  ep : ∀ i ∈ L, E i → P i ∧ (U i ∨ Knows es b i)
  dq : ∀ i ∈ L, D i → Q i
  hu : ∀ i ∈ L, Parents es b i → U i
  avoidP : NoSend L es a P
  avoidQ : NoSend L es a Q
  avoidU : NoSend L es b U
  other : NoSend L es b Q ∨ path b a es
  extP : ∀ x ∈ L, Ext L es P x → Knows es a x ∧ (U x ∨ Knows es b x)
  extQ : ∀ x ∈ L, Ext L es Q x → Knows es a x
  extU : ∀ x ∈ L, Ext L es U x → Knows es b x
end RA.Pair
