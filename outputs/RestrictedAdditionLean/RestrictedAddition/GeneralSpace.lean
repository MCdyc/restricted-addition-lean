import RestrictedAddition.GeneralPoly

namespace RA.General
open Pair Gate Grouped Tri

structure Closed (R : List Nat) (S : Space) : Prop where
  vanish : ∀ {x : Vec}, (∀ i ∈ R, x i = 0) → S x
  add : ∀ {x y}, S x → S y → S (plus x y)
  scale : ∀ (q : Rat) {x}, S x → S (sm q x)

theorem Closed.zero {R : List Nat} {S : Space} (cl : Closed R S) :
    S (fun _ => 0) := cl.vanish (fun _ _ => rfl)

def Pivot (S : Space) (k : Nat) := ∃ x, S x ∧ Degree k x
noncomputable def rank (R : List Nat) (S : Space) : Int :=
  (R.map (fun v => Tri.bit (Pivot S (R.idxOf v)))).sum

def hull (R : List Nat) (s : Space) : Space :=
  fun x => ∀ T : Space, Closed R T → (∀ y, s y → T y) → T x

theorem hull_closed (R : List Nat) (s : Space) : Closed R (hull R s) :=
  ⟨fun {_} z _ h _ => h.vanish z,fun a b _ h f => h.add (a _ h f) (b _ h f),
    fun q {_} a _ h f => h.scale q (a _ h f)⟩
theorem hull_mem {R : List Nat} {s : Space} {x} (h : s x) :
    hull R s x := fun _ _ sub => sub x h

end RA.General

