import RestrictedAddition.Allocation

namespace RA.Grouped

private theorem take_cons (i : Nat) (L B : List Nat) (M : Marks) :
    (B.map (takeCount (i::L) M)).sum =
      (B.filter fun v => decide (v ∈ M i)).length + (B.map (takeCount L M)).sum := by
  induction B with
  | nil => rfl
  | cons v B ih =>
    by_cases hv : v ∈ M i <;> simp [takeCount,hv] at ih ⊢ <;> omega

private theorem sum_cover {L B : List Nat} {M : Marks} {f g : Nat → Nat}
    (h : ∀ i ∈ L, f i ≤ g i + (B.filter fun v => decide (v ∈ M i)).length) :
    (L.map f).sum ≤ (L.map g).sum + (B.map (takeCount L M)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := h i List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [take_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

/-- Outside B, the marks of a row fit into the room belonging to A.
Thus B receives at least its credit in any complete allocation. -/
theorem local_cover {es : History} {L R A B : List Nat} {t : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (p : (A++B).Perm R) :
    (L.map (credit es L B [] A.length t)).sum ≤ (B.map (takeCount L M)).sum := by
  have split := room_step w (F := []) (A := A) (B := B) (by simpa using p)
  have bound : (L.map (room es (A++B) t)).sum ≤
      (L.map (room es A t)).sum + (B.map (takeCount L M)).sum := by
    apply sum_cover
    intro i hi
    have eq : room es (A++B) t i = (M i).length := by
      have same : sends es (A++B) i = sends es R i :=
        (p.filter (fun x => decide ((x,i) ∈ es))).length_eq
      rw [m.size i hi]
      unfold room
      rw [same,p.length_eq]
    let free := A.filter (fun x => !(decide ((x,i) ∈ es)))
    have sub : M i ⊆ free ++ B.filter (fun x => decide (x ∈ M i)) := by
      intro x hx
      apply List.mem_append.mpr
      rcases List.mem_append.mp (p.mem_iff.mpr (m.sub i hi hx)) with ha | hb
      · exact .inl (List.mem_filter.mpr ⟨ha,by simp [m.avoid i hi x hx]⟩)
      · exact .inr (List.mem_filter.mpr ⟨hb,decide_eq_true hx⟩)
    have cap := (m.nd i hi).length_le_of_subset sub
    rw [List.length_append] at cap
    have slots : sends es A i + free.length = A.length := by
      simpa only [List.length_append,sends,free] using
        (List.filter_append_perm (fun x => decide ((x,i) ∈ es)) A).length_eq
    unfold room at eq ⊢
    omega
  omega

private theorem small_group {es : History} {L R A B : List Nat} {t : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (p : (A++B).Perm R)
    (size : B.length = 1 ∨ B.length = 2) :
    (B.map (deg es)).sum ≤ B.length * A.length + unitBound B.length B.length +
      (B.map (takeCount L M)).sum := by
  have fit : Fits es L B [] A.length A.length := by simp [Fits,sends]
  exact Nat.le_trans (group_bound w (by simpa using p) size fit)
    (Nat.add_le_add_left (local_cover w m p) _)

theorem mark_one {es : History} {L R : List Nat} {t x : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (hx : x ∈ R) :
    deg es x + 1 ≤ R.length + takeCount L M x := by
  have p : (R.erase x ++ [x]).Perm R :=
    List.perm_append_comm.trans (List.perm_cons_erase hx).symm
  have count := small_group w m p (.inl rfl)
  have len := p.length_eq
  simp [unitBound] at len count
  omega

theorem mark_two {es : History} {L R : List Nat} {t x y : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (hx : x ∈ R) (hy : y ∈ R)
    (ne : x ≠ y) :
    deg es x + deg es y + 3 ≤ 2 * R.length + takeCount L M x + takeCount L M y := by
  have hy' := (List.mem_erase_of_ne ne.symm).mpr hy
  have p : ((R.erase x).erase y ++ [x,y]).Perm R :=
    List.perm_append_comm.trans
      (((List.perm_cons_erase hy').symm.cons x).trans (List.perm_cons_erase hx).symm)
  have count := small_group w m p (.inr rfl)
  have len := p.length_eq
  have two : unitBound 2 2 = 1 := by decide
  simp [two] at len count
  omega

end RA.Grouped
