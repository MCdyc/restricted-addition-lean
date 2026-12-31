import RestrictedAddition.FiveDefs

namespace RA.Five
open Pair Grouped

variable {es : History} {L : List Nat} {a b c t i : Nat} {late : Bool} {P Q U W R : Pred}

/-- In either order of the cuts, an X and a Y mark together rule out
    two senders, while X and Z together rule out all three. -/
private theorem send_limit (h : Cert es L a b c late P Q U W R) (hi : i ∈ L) :
    (X late P Q U W R i → sends es [a,b,c] i ≤ ka late) ∧
    (Y late P Q U W R i → sends es [a,b,c] i ≤ 2) ∧
    (Z late P Q U W R i → sends es [a,b,c] i ≤ kc late) ∧
    (X late P Q U W R i → Y late P Q U W R i → sends es [a,b,c] i ≤ 1) ∧
    (X late P Q U W R i → Z late P Q U W R i → sends es [a,b,c] i = 0) := by
  have ma := h.ma i hi
  have mb := h.mb i hi
  have mc := h.mc i hi
  cases late <;> by_cases ha : (a,i) ∈ es <;> by_cases hb : (b,i) ∈ es <;>
    by_cases hc : (c,i) ∈ es <;>
    simp [X,Y,Z,ka,kc,sends,ha,hb,hc] <;> grind

/-- Initial segments in the ordinary topological order give three
    mark families. Their joint use of any row fits both its missing
    senders and its residual capacity. -/
theorem charge (w : Setup es L [a,b,c] t) (h : Cert es L a b c late P Q U W R) :
    Tri.slots es L (X late P Q U W R) (t-ka late) +
    Tri.slots es L (Y late P Q U W R) (t-2) +
    Tri.slots es L (Z late P Q U W R) (t-kc late) ≤
      (L.map (room es [a,b,c] t)).sum := by
  have nd : (a::b::c::L).Nodup := w.nd
  have base : Loose es L b c :=
    ⟨fun f hf => (w.hi f hf).2.2,w.hf,(List.nodup_cons.mp nd).2,w.ho,w.hc⟩
  obtain ⟨A,an,asub,al,ax⟩ := mark_loose base (X late P Q U W R) (t-ka late)
  obtain ⟨B,bn,bsub,bl,by'⟩ := mark_loose base (Y late P Q U W R) (t-2)
  obtain ⟨C,cn,csub,cl,cz⟩ := mark_loose base (Z late P Q U W R) (t-kc late)
  unfold Tri.slots
  rw [← al,← bl,← cl]
  have pay := room_step (A:=[]) (B:=[a,b,c]) (F:=[]) w (List.Perm.refl _)
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) pay)
  apply Tri.marks_total an asub bn bsub cn csub
  intro i hi
  obtain ⟨hx,hy,hz,hxy,hxz⟩ := send_limit h hi
  have ha : i ∈ A → sends es [a,b,c] i ≤ ka late ∧ ordinary es L i < t-ka late :=
    fun m => ⟨hx (ax i m).1,(ax i m).2⟩
  have hb : i ∈ B → sends es [a,b,c] i ≤ 2 ∧ ordinary es L i < t-2 :=
    fun m => ⟨hy (by' i m).1,(by' i m).2⟩
  have hc : i ∈ C → sends es [a,b,c] i ≤ kc late ∧ ordinary es L i < t-kc late :=
    fun m => ⟨hz (cz i m).1,(cz i m).2⟩
  have hab : i ∈ A → i ∈ B → sends es [a,b,c] i ≤ 1 :=
    fun x y => hxy (ax i x).1 (by' i y).1
  have hac : i ∈ A → i ∈ C → sends es [a,b,c] i = 0 :=
    fun x z => hxz (ax i x).1 (cz i z).1
  unfold credit
  rw [show sends es [] i = 0 from rfl]
  cases late <;> by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> by_cases z : i ∈ C <;>
    simp [x,y,z,ka,kc] at ha hb hc hab hac ⊢ <;> omega

end RA.Five

