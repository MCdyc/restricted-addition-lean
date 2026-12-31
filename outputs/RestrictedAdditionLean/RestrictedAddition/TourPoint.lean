import RestrictedAddition.TourCheck

namespace RA.Tour
open Pair

private theorem nat_bit (x : Bool) : (x.toNat : Int) = Tri.bit x := by
  cases x <;> simp [Tri.bit]

private theorem below {P : Prop} {x : Bool} (h : P → x) : Tri.bit P ≤ (x.toNat : Int) := by
  rw [nat_bit]
  unfold Tri.bit
  split <;> split <;> grind

/-- A boundary charge requires both a new layer membership and the
absence of that membership at the sender. -/
private theorem bound_slot {es : History} {L : List Nat} {i a : Nat}
    (f : Nat → Bool) {y : Bool} (inc : ∀ j ∈ L, (i,j) ∈ es → f j → y) :
    slot (f i) y (reaches i a es) ≤
      min (Tri.bit (f i)) (Tri.bit (Knows es a i) - Tri.bit (Ext L es (fun j => f j) i)) := by
  have bd : Tri.bit (Ext L es (fun j => f j) i) ≤ ((y && !(f i)).toNat : Int) := by
    apply below
    rintro ⟨hn,j,hj,hf,he⟩
    exact Bool.and_eq_true _ _ |>.mpr ⟨inc j hj he hf,by simpa using hn⟩
  have eq : ((reaches i a es).toNat : Int) = Tri.bit (Knows es a i) := by
    rw [nat_bit,propext (reaches_spec i a es)]
    rfl
  unfold slot
  rw [nat_bit (f i),eq]
  omega

theorem point {es : History} {L : List Nat} {a b c : Nat} {m : Mode} {S : Nat → Mask}
    (h : Certificate es L a b c m S) (ok : ∀ s k, safe m s k) (i : Nat) (hi : i ∈ L) :
    Tri.bit (Parents es a i) + Tri.bit (Parents es b i) + Tri.bit (Parents es c i) ≤
      min (Tri.bit ((layer m (S i)).x)) (Tri.bit (Knows es a i) -
        Tri.bit (Ext L es (fun j => (layer m (S j)).x) i)) +
      min (Tri.bit ((layer m (S i)).y)) (Tri.bit (Knows es b i) -
        Tri.bit (Ext L es (fun j => (layer m (S j)).y) i)) +
      min (Tri.bit ((layer m (S i)).z)) (Tri.bit (Knows es c i) -
        Tri.bit (Ext L es (fun j => (layer m (S j)).z) i)) := by
  have step (j : Nat) (hj : j ∈ L) (e : (i,j) ∈ es) :=
    monotone (m:=m) (h.edge i hi j hj e)
  refine Int.le_trans (Int.add_le_add (Int.add_le_add (below (h.left i hi))
    (below (h.mid i hi))) (below (h.right i hi))) ?_
  have table := ok (S i) (known es a b c i)
  unfold safe at table
  exact Int.le_trans table (Int.add_le_add (Int.add_le_add
    (bound_slot (fun j => (layer m (S j)).x) (fun j hj e => (step j hj e).1))
    (bound_slot (fun j => (layer m (S j)).y) (fun j hj e => (step j hj e).2.1)))
    (bound_slot (fun j => (layer m (S j)).z) (fun j hj e => (step j hj e).2.2)))

end RA.Tour
