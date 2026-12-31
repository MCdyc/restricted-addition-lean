import RestrictedAddition.Allocation

namespace RA.Grouped

/-- Keep the first available exceptional vertices in the given order. -/
theorem allocate {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) : ∃ M, Allocation es L R t M := by
  let p (i v : Nat) := decide ((v,i) ∈ es)
  let free (i : Nat) := R.filter (fun v => !p i v)
  let M : Marks := fun i => (free i).take (room es R t i)
  have sub (i : Nat) : M i ⊆ free i := List.take_subset _ _
  refine ⟨M,?_,?_,?_,?_⟩
  · intro i _
    exact List.Nodup.sublist (List.take_sublist _ _) ((List.nodup_append.mp w.nd).1.filter _)
  · intro i _ v hv
    exact (List.mem_filter.mp (sub i hv)).1
  · intro i _ v hv
    simpa [p] using (List.mem_filter.mp (sub i hv)).2
  · intro i _
    have h : sends es R i + (free i).length = R.length := by
      simpa only [List.length_append,sends,free,p] using (List.filter_append_perm (p i) R).length_eq
    unfold M
    rw [List.length_take,Nat.min_eq_left]
    unfold room
    omega

private theorem add_row (R L : List Nat) (M : Marks) (i : Nat) :
    (R.map (takeCount (i::L) M)).sum =
      (R.filter fun v => decide (v ∈ M i)).length + (R.map (takeCount L M)).sum := by
  induction R with
  | nil => simp
  | cons v R ih =>
    by_cases h : v ∈ M i <;> simp [takeCount,h] at ih ⊢ <;> omega

private theorem mark_count {R X : List Nat} (hd : R.Nodup) (nd : X.Nodup) (sub : X ⊆ R) :
    (R.filter fun v => decide (v ∈ X)).length = X.length := by
  apply Nat.le_antisymm
  · exact List.Nodup.length_le_of_subset (hd.filter _)
      (fun {_} h => of_decide_eq_true (List.mem_filter.mp h).2)
  · exact nd.length_le_of_subset
      (fun {_} h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩)

/-- Count the same marks first by exceptional vertex, then by ordinary row. -/
theorem allocation_sum {es : History} {L R : List Nat} {t : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) :
    (R.map (takeCount L M)).sum = (L.map (room es R t)).sum := by
  have hd := (List.nodup_append.mp w.nd).1
  suffices ∀ V : List Nat, V ⊆ L →
      (R.map (takeCount V M)).sum = (V.map (room es R t)).sum from
    this L (List.Subset.refl _)
  intro V
  induction V with
  | nil =>
    have hz : takeCount [] M = fun _ => 0 := rfl
    simp [hz,List.map_const',List.sum_replicate_nat]
  | cons i V ih =>
    intro h
    obtain ⟨hi,hv⟩ := List.cons_subset.mp h
    rw [add_row,ih hv,mark_count hd (m.nd i hi) (m.sub i hi),m.size i hi,
      List.map_cons,List.sum_cons]

/-- The selection at one ordinary row can be prescribed independently. -/
theorem choose_marks {es : History} {L R : List Nat} {t i : Nat}
    (w : Setup es L R t) (hi : i ∈ L) (X : List Nat) (nd : X.Nodup) (sub : X ⊆ R)
    (miss : ∀ v ∈ X, (v,i) ∉ es) (sz : X.length = room es R t i) :
    ∃ M, Allocation es L R t M ∧ M i = X := by
  obtain ⟨M,m⟩ := allocate w
  let N : Marks := fun j => if j = i ∧ j ∈ L then X else M j
  have exact_i : N i = X := by simp [N,hi]
  have local_data (j : Nat) (hj : j ∈ L) :
      (N j).Nodup ∧ N j ⊆ R ∧ (∀ v ∈ N j, (v,j) ∉ es) ∧ (N j).length = room es R t j := by
    by_cases eq : j = i
    · subst j
      rw [exact_i]
      exact ⟨nd,sub,miss,sz⟩
    · rw [show N j = M j by simp [N,eq]]
      exact ⟨m.nd j hj,m.sub j hj,m.avoid j hj,m.size j hj⟩
  exact ⟨N,⟨fun j hj => (local_data j hj).1,
           fun j hj => (local_data j hj).2.1,
           fun j hj => (local_data j hj).2.2.1,
           fun j hj => (local_data j hj).2.2.2⟩,exact_i⟩

end RA.Grouped
