import RestrictedAddition.TriDefs

namespace RA.Tri
open Pair Grouped

theorem marks_total {L A B C : List Nat} {g : Nat → Nat}
    (an : A.Nodup) (asub : A ⊆ L) (bn : B.Nodup) (bsub : B ⊆ L)
    (cn : C.Nodup) (csub : C ⊆ L)
    (bound : ∀ i ∈ L, (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) +
      (if i ∈ C then 1 else 0) ≤ g i) :
    A.length + B.length + C.length ≤ (L.map g).sum := by
  have le {T : List Nat} (nd : T.Nodup) (sub : T ⊆ L) :
      T.length ≤ (L.filter fun i => decide (i ∈ T)).length :=
    nd.length_le_of_subset (fun _ hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (le an asub) (le bn bsub)) (le cn csub)) ?_
  clear le asub bsub csub
  induction L with
  | nil => simp
  | cons i L ih =>
    have top := bound i List.mem_cons_self
    have rem := ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))
    by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> by_cases z : i ∈ C <;>
      simp [x,y,z] at top ⊢ <;> omega

variable {es : History} {L R D : List Nat} {a b c i t : Nat} {P Q U V W : Pred}

private theorem send_limit (h : RA.Tri.Cut es L a b c P Q U V W) (hi : i ∈ L) :
    (J P U W i → sends es [a,b,c] i ≤ 2) ∧
    (K P U V W i → sends es [a,b,c] i ≤ 1) ∧
    (Z P Q U V W i → sends es [a,b,c] i ≤ 1) ∧
    (K P U V W i → Z P Q U V W i → sends es [a,b,c] i = 0) := by
  have p := h.fst.missP i hi
  have qa := h.fst.missQ i hi
  have qb := h.fst.missB i hi
  have u := h.snd.missP i hi
  have vb := h.snd.missQ i hi
  have vc := h.snd.missB i hi
  have w := h.missW i hi
  by_cases ha : (a,i) ∈ es <;> by_cases hb : (b,i) ∈ es <;> by_cases hc : (c,i) ∈ es <;>
    simp [J,K,Z,sends,ha,hb,hc] <;> grind

/-- Each of the three initial segments pays one unit per marked row.
    A row in both of the last two segments has no exceptional senders;
    membership in the first segment further lowers its ordinary degree. -/
theorem tri_credit (w : Setup es L R t) (p : (D++[a,b,c]).Perm R)
    (h : RA.Tri.Cut es L a b c P Q U V W) :
    cost es L P Q U V W (t-D.length) ≤ (L.map (credit es L [a,b,c] [] D.length t)).sum := by
  have sub : [a,b,c].Sublist (D++[a,b,c]) := List.sublist_append_right _ _
  have nd : (a::b::c::L).Nodup :=
    (sub.append_right L).nodup ((p.append_right L).symm.nodup w.nd)
  have base : Loose es L b c :=
    ⟨fun f hf => (w.hi f hf).2.2,w.hf,(List.nodup_cons.mp nd).2,w.ho,w.hc⟩
  obtain ⟨A,an,asub,al,aj⟩ := mark_loose base (J P U W) (t-D.length-2)
  obtain ⟨B,bn,bsub,bl,bk⟩ := mark_loose base (K P U V W) (t-D.length-1)
  obtain ⟨C,cn,csub,cl,cz⟩ := mark_loose base (Z P Q U V W) (t-D.length-1)
  unfold cost slots
  rw [← al,← bl,← cl]
  apply marks_total an asub bn bsub cn csub
  intro i hi
  obtain ⟨hj,hk,hz,hkz⟩ := send_limit h hi
  have ha : i ∈ A → sends es [a,b,c] i ≤ 2 ∧ ordinary es L i < t-D.length-2 :=
    fun x => ⟨hj (aj i x).1,(aj i x).2⟩
  have hb : i ∈ B → sends es [a,b,c] i ≤ 1 ∧ ordinary es L i < t-D.length-1 :=
    fun y => ⟨hk (bk i y).1,(bk i y).2⟩
  have hc : i ∈ C → sends es [a,b,c] i ≤ 1 ∧ ordinary es L i < t-D.length-1 :=
    fun z => ⟨hz (cz i z).1,(cz i z).2⟩
  have hbc : i ∈ B → i ∈ C → sends es [a,b,c] i = 0 :=
    fun y z => hkz (bk i y).1 (cz i z).1
  unfold credit
  rw [show sends es [] i = 0 from rfl]
  by_cases x : i ∈ A <;> by_cases y : i ∈ B <;> by_cases z : i ∈ C <;>
    simp [x,y,z] at ha hb hc hbc ⊢ <;> omega

/-- With no preceding group, these credits fit in the total room. -/
theorem tri_charge (w : Setup es L [a,b,c] t) (h : RA.Tri.Cut es L a b c P Q U V W) :
    cost es L P Q U V W t ≤ (L.map (room es [a,b,c] t)).sum := by
  have bound := tri_credit (D:=[]) w (List.Perm.refl _) h
  have pay := room_step (A:=[]) (B:=[a,b,c]) (F:=[]) w (List.Perm.refl _)
  exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_left _ _) pay)

end RA.Tri

