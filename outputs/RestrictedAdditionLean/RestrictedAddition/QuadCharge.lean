import RestrictedAddition.CutExamples

namespace RA.Quad
open Pair Grouped

private theorem marks_total {L A B C D : List Nat} {g : Nat → Nat}
    (an : A.Nodup) (asub : A ⊆ L) (bn : B.Nodup) (bsub : B ⊆ L)
    (cn : C.Nodup) (csub : C ⊆ L) (dn : D.Nodup) (dsub : D ⊆ L)
    (bound : ∀ i ∈ L, (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) +
      (if i ∈ C then 1 else 0) + (if i ∈ D then 1 else 0) ≤ g i) :
    A.length + B.length + C.length + D.length ≤ (L.map g).sum := by
  have le {T : List Nat} (nd : T.Nodup) (sub : T ⊆ L) :
      T.length ≤ L.countP (fun i => decide (i ∈ T)) := by
    rw [List.countP_eq_length_filter]
    exact nd.length_le_of_subset (fun _ hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (le an asub) (le bn bsub)) (le cn csub)) (le dn dsub)) ?_
  clear le asub bsub csub dsub
  induction L with
  | nil => simp
  | cons i L ih =>
    have front := bound i List.mem_cons_self
    have rest := ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))
    simp only [List.countP_cons,decide_eq_true_eq,List.map_cons,List.sum_cons]
    omega

/-- A mark in layer j requires at most j exceptional senders and fewer
    than t-j ordinary senders. For every row, all its marks therefore
    fit into the unused places of its four exceptional senders. -/
theorem quad_charge {es : History} {L : List Nat} {a b c d t : Nat} {X Y Z W : Pred}
    (w : Setup es L [a,b,c,d] t)
    (ok : ∀ i ∈ L, (X i → sends es [a,b,c,d] i ≤ 0) ∧
      (Y i → sends es [a,b,c,d] i ≤ 1) ∧ (Z i → sends es [a,b,c,d] i ≤ 2) ∧
      (W i → sends es [a,b,c,d] i ≤ 3)) :
    Tri.slots es L X t + Tri.slots es L Y (t-1) + Tri.slots es L Z (t-2) +
      Tri.slots es L W (t-3) ≤ (L.map (room es [a,b,c,d] t)).sum := by
  have nd : (a::b::c::d::L).Nodup := w.nd
  have base : Loose es L c d :=
    ⟨fun e he => (w.hi e he).2.2,w.hf,
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2,w.ho,w.hc⟩
  obtain ⟨A,an,asub,al,ax⟩ := mark_loose base X t
  obtain ⟨B,bn,bsub,bl,by'⟩ := mark_loose base Y (t-1)
  obtain ⟨C,cn,csub,cl,cz⟩ := mark_loose base Z (t-2)
  obtain ⟨D,dn,dsub,dl,dw⟩ := mark_loose base W (t-3)
  unfold Tri.slots
  rw [← al,← bl,← cl,← dl]
  have pay := room_step (A:=[]) (B:=[a,b,c,d]) (F:=[]) w (List.Perm.refl _)
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) pay)
  apply marks_total an asub bn bsub cn csub dn dsub
  intro i hi
  obtain ⟨hx,hy,hz,hw⟩ := ok i hi
  have ha : i ∈ A → sends es [a,b,c,d] i ≤ 0 ∧ ordinary es L i < t :=
    fun m => ⟨hx (ax i m).1,(ax i m).2⟩
  have hb : i ∈ B → sends es [a,b,c,d] i ≤ 1 ∧ ordinary es L i < t-1 :=
    fun m => ⟨hy (by' i m).1,(by' i m).2⟩
  have hc : i ∈ C → sends es [a,b,c,d] i ≤ 2 ∧ ordinary es L i < t-2 :=
    fun m => ⟨hz (cz i m).1,(cz i m).2⟩
  have hd : i ∈ D → sends es [a,b,c,d] i ≤ 3 ∧ ordinary es L i < t-3 :=
    fun m => ⟨hw (dw i m).1,(dw i m).2⟩
  unfold credit
  rw [show sends es [] i = 0 from rfl]
  by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> by_cases z : i ∈ C <;> by_cases u : i ∈ D <;>
    simp [x,y,z,u] at ha hb hc hd ⊢ <;> omega

end RA.Quad

