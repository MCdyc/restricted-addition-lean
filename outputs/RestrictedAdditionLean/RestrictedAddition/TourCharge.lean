import RestrictedAddition.TourCheck

namespace RA.Tour
open Pair Grouped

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

theorem tour_credit {es : History} {L R D : List Nat} {a b c t : Nat} {m : Mode} {S : Nat → Mask}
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

theorem tour_charge {es : History} {L : List Nat} {a b c t : Nat} {m : Mode} {S : Nat → Mask}
    (w : Setup es L [a,b,c] t) (h : Certificate es L a b c m S) (ok : ∀ s, enough m s) :
    Tri.slots es L (fun i => (layer m (S i)).x) (t-capA m) +
      Tri.slots es L (fun i => (layer m (S i)).y) (t-capB m) +
      Tri.slots es L (fun i => (layer m (S i)).z) (t-2) ≤
      (L.map (room es [a,b,c] t)).sum := by
  have bound := tour_credit (D:=[]) (List.Perm.refl _) w h ok
  have pay := room_step (A:=[]) (B:=[a,b,c]) (F:=[]) w (List.Perm.refl _)
  exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_left _ _) pay)

end RA.Tour

