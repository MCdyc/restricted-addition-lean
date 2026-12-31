import RestrictedAddition.GateTables
import RestrictedAddition.GateCount

namespace RA.Gate
open Pair Grouped
open Tour (Mask Out slot known)

private theorem nat_bit (x : Bool) : (x.toNat : Int) = Tri.bit x := by
  cases x <;> simp [Tri.bit]

theorem below {P : Prop} {x : Bool} (h : P → x) : Tri.bit P ≤ (x.toNat : Int) := by
  rw [nat_bit]
  unfold Tri.bit
  split <;> split <;> grind

/-- A boundary charge requires both a new layer membership and the
absence of that membership at the sender. -/
theorem bound_slot {es : History} {L : List Nat} {i a : Nat}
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

private theorem certified_free {es : History} {L : List Nat} {a b c i : Nat}
    {m : Mode} {S : Nat → Mask} (h : Certificate es L a b c m S) (hi : i ∈ L) :
    free m (S i) + sends es [a,b,c] i ≤ 3 := by
  have one {v : Nat} {x : Bool} (avoid : x → (v,i) ∉ es) :
      x.toNat + edge es v i ≤ 1 := by
    cases x with
    | false => unfold edge; split <;> decide
    | true => simp [edge,avoid rfl]
  have ha := one (h.ma i hi)
  have hb := one (h.mb i hi)
  have hc := one (h.mc i hi)
  have eq : sends es [a,b,c] i = edge es a i + edge es b i + edge es c i := by
    by_cases ea : (a,i) ∈ es <;> by_cases eb : (b,i) ∈ es <;> by_cases ec : (c,i) ∈ es <;>
      simp [sends,edge,ea,eb,ec]
  unfold free
  omega

private theorem counted {p : Prop} [Decidable p] {x : Bool} (h : p → x) :
    (if p then 1 else 0) ≤ x.toNat := by
  by_cases hp : p <;> simp [*]

private theorem counted_below {p : Prop} [Decidable p] {x : Bool} {d t k n : Nat}
    (h : p → x ∧ d < t-k) (bound : t ≤ d+n) :
    (if p then 1 else 0) ≤ (x && decide (k < n)).toNat := by
  apply counted
  intro hp
  obtain ⟨hx,hk⟩ := h hp
  simp [hx, show k < n by omega]

/-- With at least three ordinary places left all layers can mark the row.
    With two places left only the first two layers may mark it. With one
    place left only the first layer may mark it. -/
private theorem per_row {m : Mode} {s : Mask} {d t e : Nat}
    {i : Nat} {A B C : List Nat} (cert : enough m s) (limit : free m s + e ≤ 3)
    (ha : i ∈ A → (layer m s).x ∧ d < t-capA m)
    (hb : i ∈ B → (layer m s).y ∧ d < t-capB m)
    (hc : i ∈ C → (layer m s).z ∧ d < t-2) :
    (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) + (if i ∈ C then 1 else 0) ≤
      min (3-e) (t-(d+e)) := by
  obtain ⟨all,two,one⟩ := cert
  by_cases far : d+3 ≤ t
  · have a := counted (fun x => (ha x).1)
    have b := counted (fun x => (hb x).1)
    have c := counted (fun x => (hc x).1)
    omega
  have nc : i ∉ C := fun x => by have := (hc x).2; omega
  rw [ite_eq_right nc]
  by_cases mid : d+2 ≤ t
  · have a := counted_below (n:=2) ha (by omega)
    have b := counted_below (n:=2) hb (by omega)
    omega
  have nb : i ∉ B := fun x => by
    have := (hb x).2
    unfold capB at this
    omega
  rw [ite_eq_right nb]
  by_cases near : d+1 ≤ t
  · have a := counted_below (n:=1) ha (by omega)
    omega
  have na : i ∉ A := fun x => by have := (ha x).2; omega
  simp [na]

theorem gate_credit {es : History} {L R D : List Nat} {a b c t : Nat} {m : Mode} {S : Nat → Mask}
    (p : (D++[a,b,c]).Perm R) (w : Setup es L R t) (h : Certificate es L a b c m S) (ok : ∀ s, enough m s) :
    Tri.slots es L (fun i => (layer m (S i)).x) (t-D.length-capA m) +
      Tri.slots es L (fun i => (layer m (S i)).y) (t-D.length-capB m) +
      Tri.slots es L (fun i => (layer m (S i)).z) (t-D.length-2) ≤
      (L.map (credit es L [a,b,c] [] D.length t)).sum := by
  have sub : [a,b,c].Sublist (D++[a,b,c]) := List.sublist_append_right _ _
  have nd : (a::b::c::L).Nodup :=
    (sub.append_right L).nodup ((p.append_right L).symm.nodup w.nd)
  have base : Loose es L b c :=
    ⟨fun f hf => (w.hi f hf).2.2,w.hf,(List.nodup_cons.mp nd).2,w.ho,w.hc⟩
  obtain ⟨A,an,asub,al,ax⟩ := mark_loose base (fun i => (layer m (S i)).x) (t-D.length-capA m)
  obtain ⟨B,bn,bsub,bl,by'⟩ := mark_loose base (fun i => (layer m (S i)).y) (t-D.length-capB m)
  obtain ⟨C,cn,csub,cl,cz⟩ := mark_loose base (fun i => (layer m (S i)).z) (t-D.length-2)
  unfold Tri.slots
  rw [← al,← bl,← cl]
  apply Tri.marks_total an asub bn bsub cn csub
  intro i hi
  unfold credit
  rw [show sends es [] i = 0 from rfl, Nat.add_zero, Nat.add_comm (ordinary es L i) D.length,
    Nat.add_assoc D.length, ← Nat.sub_sub]
  exact per_row (ok (S i)) (certified_free h hi) (ax i) (by' i) (cz i)

theorem gate_charge {es : History} {L : List Nat} {a b c t : Nat} {m : Mode} {S : Nat → Mask}
    (w : Setup es L [a,b,c] t) (h : Certificate es L a b c m S) (ok : ∀ s, enough m s) :
    Tri.slots es L (fun i => (layer m (S i)).x) (t-capA m) +
      Tri.slots es L (fun i => (layer m (S i)).y) (t-capB m) +
      Tri.slots es L (fun i => (layer m (S i)).z) (t-2) ≤
      (L.map (room es [a,b,c] t)).sum := by
  have bound := gate_credit (D:=[]) (List.Perm.refl _) w h ok
  have pay := room_step (A:=[]) (B:=[a,b,c]) (F:=[]) w (List.Perm.refl _)
  exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_left _ _) pay)

theorem certificate_bound {es : History} {L : List Nat} {a b c t : Nat}
    {m : Mode} {S : Nat → Mask} (w : Setup es L [a,b,c] t)
    (h : Certificate es L a b c m S)
    (ba : (b,a) ∉ es) (ca : (c,a) ∉ es) (cb : (c,b) ∉ es) :
    deg es a + deg es b + deg es c ≤ (L.map (room es [a,b,c] t)).sum + 3 := by
  have cap := gate_capacity w ba ca cb
  obtain ⟨hba,hca,hcb⟩ := h.facts
  rw [← hba,← hca,← hcb] at cap
  have charge := gate_charge w h (all_enough m)
  refine Nat.le_trans ?_ (Nat.add_le_add_right charge 3)
  exact gate_count (u:=capA m) (v:=capB m) (z:=2)
    (X:=fun i => (layer m (S i)).x) (Y:=fun i => (layer m (S i)).y)
    (Z:=fun i => (layer m (S i)).z) w cap (point h (all_safe m))

end RA.Gate
