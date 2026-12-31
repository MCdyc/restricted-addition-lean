import RestrictedAddition.WheelLayer

namespace RA.Wheel
open Pair Grouped

variable {es : History} {L D T : List Nat} {a b c i t : Nat} {P Q U V W R : Pred}

/-- An X-mark rules out every exceptional sender. A Z-mark rules out
at least two, and a Y-mark rules out at least one. -/
private theorem send_limit (h : Wheel es L a b c P Q U V W R) (hi : i ∈ L) :
    (X P Q U V W R i → sends es [a,b,c] i = 0) ∧
    (Y P Q U V W R i → sends es [a,b,c] i ≤ 2) ∧
    (Z P Q U V W R i → sends es [a,b,c] i ≤ 1) := by
  have ma := h.ma i hi
  have mb := h.mb i hi
  have mc := h.mc i hi
  by_cases ha : (a,i) ∈ es <;> by_cases hb : (b,i) ∈ es <;> by_cases hc : (c,i) ∈ es <;>
    simp [X,Y,Z,sends,ha,hb,hc] <;> grind

/-- The three marks can use the remaining places after a prefix D. -/
theorem wheel_credit (w : Setup es L T t) (p : (D++[a,b,c]).Perm T)
    (h : Wheel es L a b c P Q U V W R) :
    Tri.slots es L (X P Q U V W R) (t-D.length) +
    Tri.slots es L (Y P Q U V W R) (t-D.length-2) +
    Tri.slots es L (Z P Q U V W R) (t-D.length-1) ≤
      (L.map (credit es L [a,b,c] [] D.length t)).sum := by
  have sub : [a,b,c].Sublist (D++[a,b,c]) := List.sublist_append_right _ _
  have nd : (a::b::c::L).Nodup :=
    (sub.append_right L).nodup ((p.append_right L).symm.nodup w.nd)
  have base : Loose es L b c :=
    ⟨fun f hf => (w.hi f hf).2.2,w.hf,(List.nodup_cons.mp nd).2,w.ho,w.hc⟩
  obtain ⟨A,an,asub,al,ax⟩ := mark_loose base (X P Q U V W R) (t-D.length)
  obtain ⟨B,bn,bsub,bl,by'⟩ := mark_loose base (Y P Q U V W R) (t-D.length-2)
  obtain ⟨C,cn,csub,cl,cz⟩ := mark_loose base (Z P Q U V W R) (t-D.length-1)
  unfold Tri.slots
  rw [← al,← bl,← cl]
  apply Tri.marks_total an asub bn bsub cn csub
  intro i hi
  obtain ⟨hx,hy,hz⟩ := send_limit h hi
  have ha : i ∈ A → sends es [a,b,c] i = 0 ∧ ordinary es L i < t-D.length :=
    fun m => ⟨hx (ax i m).1,(ax i m).2⟩
  have hb : i ∈ B → sends es [a,b,c] i ≤ 2 ∧ ordinary es L i < t-D.length-2 :=
    fun m => ⟨hy (by' i m).1,(by' i m).2⟩
  have hc : i ∈ C → sends es [a,b,c] i ≤ 1 ∧ ordinary es L i < t-D.length-1 :=
    fun m => ⟨hz (cz i m).1,(cz i m).2⟩
  unfold credit
  rw [show sends es [] i = 0 from rfl]
  by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> by_cases z : i ∈ C <;>
    simp [x,y,z] at ha hb hc ⊢ <;> omega

theorem wheel_charge (w : Setup es L [a,b,c] t) (h : Wheel es L a b c P Q U V W R) :
    Tri.slots es L (X P Q U V W R) t +
    Tri.slots es L (Y P Q U V W R) (t-2) +
    Tri.slots es L (Z P Q U V W R) (t-1) ≤
      (L.map (room es [a,b,c] t)).sum := by
  have bound := wheel_credit (D:=[]) w (List.Perm.refl _) h
  have pay := room_step (A:=[]) (B:=[a,b,c]) (F:=[]) w (List.Perm.refl _)
  exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_left _ _) pay)

end RA.Wheel

