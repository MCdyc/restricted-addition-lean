import RestrictedAddition.GroupDefs

namespace RA.Grouped

private theorem add_on {L : List Nat} {f g u : Nat → Nat}
    (h : ∀ i ∈ L, f i + g i ≤ u i) :
    (L.map f).sum + (L.map g).sum ≤ (L.map u).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := h i List.mem_cons_self
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem split_deg {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) (i : Nat) : deg es i ≤ ordinary es L i + sends es R i := by
  have sub : senders i es ⊆ ((senders i es).filter fun j => decide (j ∈ L)) ++
      (R.filter fun j => decide ((j,i) ∈ es)) := by
    intro j hj
    have he := mem_senders.mp hj
    have mem : j ∈ R ++ L := (w.hi _ he).1
    rcases List.mem_append.mp mem with h | h
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h,decide_eq_true he⟩))
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hj,decide_eq_true h⟩))
  simpa only [List.length_append,deg,ordinary,sends] using (senders_nodup w.hf i).length_le_of_subset sub

private theorem deg_cap {es : History} {L R : List Nat} {t i : Nat}
    (w : Setup es L R t) (hi : i ∈ L) : deg es i ≤ t := by
  obtain ⟨S,cover,hl⟩ := w.cap i (List.mem_append.mpr (.inr hi))
  have nd : (i :: senders i es).Nodup := List.nodup_cons.mpr
    ⟨fun h => (w.hi _ (mem_senders.mp h)).2.2 rfl,senders_nodup w.hf i⟩
  have sub : i :: senders i es ⊆ S := List.cons_subset.mpr
    ⟨cover i (pathRefl _ _),fun {_} h => cover _ (pathOfEdge (mem_senders.mp h))⟩
  exact Nat.le_of_succ_le_succ (Nat.le_trans (nd.length_le_of_subset sub) hl)

private theorem sends_append (es : History) (A B : List Nat) (i : Nat) :
    sends es (A ++ B) i = sends es A i + sends es B i := by
  simp [sends,List.filter_append]

private theorem sends_le (es : History) (A : List Nat) (i : Nat) : sends es A i ≤ A.length :=
  List.length_filter_le _ _

/-- The unused places from earlier groups and the credit for the new group
fit in the combined unused places, respecting each row's total budget. -/
theorem room_step {es : History} {L R A B F : List Nat} {t : Nat}
    (w : Setup es L R t) (p : (A++B++F).Perm R) :
    (L.map (room es A t)).sum + (L.map (credit es L B F A.length t)).sum ≤
      (L.map (room es (A++B) t)).sum := by
  apply add_on
  intro i _
  have eq : sends es R i = sends es (A++B++F) i :=
    (p.filter (fun j => decide ((j,i) ∈ es))).length_eq.symm
  have h := split_deg w i
  rw [eq,sends_append,sends_append] at h
  have ha := sends_le es A i
  have hb := sends_le es B i
  unfold room credit
  rw [List.length_append,sends_append]
  omega

/-- Splitting at any prefix length requires the capped prefix sum. -/
private theorem split_total {L : List Nat} {r t : Nat} (hd : L.Nodup) :
    unitBound (r+L.length) (t+1) =
      unitBound r (t+1) + (L.map (fun i => min (L.idxOf i + r) t)).sum := by
  have idx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,hd.idxOf_getElem]
  unfold unitBound
  rw [List.range_add,List.map_append,List.sum_append,Nat.add_sub_cancel,
    ← idx,List.map_map,List.map_map]
  simp only [Function.comp_def,Nat.add_comm r]

theorem room_finish_all {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) :
    (L.map (deg es)).sum + (L.map (room es R t)).sum + unitBound R.length (t+1) ≤
      unitBound (R.length+L.length) (t+1) := by
  have hd := (List.nodup_append.mp w.nd).2.1
  rw [split_total hd,Nat.add_comm _ (unitBound R.length (t+1))]
  apply Nat.add_le_add_left
  apply add_on
  intro i hi
  have ord : ordinary es L i ≤ L.idxOf i :=
    order_predecessors hd w.ho w.hf hi (fun h => (w.hi _ h).2.2 rfl)
  have hb := split_deg w i
  have hc := deg_cap w hi
  have hs := sends_le es R i
  unfold room
  omega

theorem room_finish {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) (small : R.length ≤ t+1) :
    (L.map (deg es)).sum + (L.map (room es R t)).sum + unitBound R.length R.length ≤
      unitBound (R.length+L.length) (t+1) := by
  have e : unitBound R.length R.length = unitBound R.length (t+1) := by
    unfold unitBound
    congr 1
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  rw [e]
  exact room_finish_all w

end RA.Grouped
