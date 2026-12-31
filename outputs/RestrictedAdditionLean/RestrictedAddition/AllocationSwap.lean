import RestrictedAddition.AllocationBound

namespace RA.Grouped

variable {es : History} {L R : List Nat} {t i x y : Nat} {M : Marks}

private theorem count_drop {N : Marks} (hd : L.Nodup) (hi : i ∈ L)
    (old : y ∈ M i) (new : y ∉ N i) (other : ∀ j, j ≠ i → N j = M j) :
    takeCount L N y + 1 = takeCount L M y := by
  have rest : (L.erase i).filter (fun j => decide (y ∈ N j)) =
      (L.erase i).filter (fun j => decide (y ∈ M j)) := by
    apply List.filter_congr
    intro j hj
    rw [other j (hd.mem_erase_iff.mp hj).1]
  have p := List.perm_cons_erase hi
  unfold takeCount
  rw [(p.filter (fun j => decide (y ∈ N j))).length_eq,
    (p.filter (fun j => decide (y ∈ M j))).length_eq,
    List.filter_cons_of_neg (by simpa using new), List.filter_cons_of_pos (by simpa using old),
    rest, List.length_cons]

/-- Exchange two marks at just one ordinary row. -/
theorem exchange (w : Setup es L R t) (m : Allocation es L R t M)
    (hi : i ∈ L) (hx : x ∈ R) (miss : (x,i) ∉ es) (free : x ∉ M i) (hy : y ∈ M i) :
    ∃ N, Allocation es L R t N ∧ takeCount L N y + 1 = takeCount L M y ∧
      takeCount L N x = takeCount L M x + 1 ∧ (∀ j, j ≠ i → N j = M j) := by
  let N : Marks := fun j => if j = i then x :: (M i).erase y else M j
  have eq : N i = x :: (M i).erase y := by simp [N]
  have other (j : Nat) (hj : j ≠ i) : N j = M j := by simp [N,hj]
  have hd := (List.nodup_append.mp w.nd).2.1
  have xy : y ≠ x := by intro h; subst x; contradiction
  have yout : y ∉ N i := by
    rw [eq,List.mem_cons]
    exact fun h => (m.nd i hi).not_mem_erase (h.resolve_left xy)
  have xin : x ∈ N i := by rw [eq]; exact List.mem_cons_self
  refine ⟨N,?_,count_drop hd hi hy yout other,
    (count_drop hd hi xin free (fun j hj => (other j hj).symm)).symm,other⟩
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j
      rw [eq]
      exact List.nodup_cons.mpr
        ⟨fun hm => free (List.mem_of_mem_erase hm),(m.nd i hi).erase y⟩
    · rw [other j h]
      exact m.nd j hj
  · intro j hj
    by_cases h : j = i
    · subst j
      rw [eq]
      exact List.cons_subset.mpr ⟨hx,List.erase_subset.trans (m.sub i hi)⟩
    · rw [other j h]
      exact m.sub j hj
  · intro j hj
    by_cases h : j = i
    · subst j
      rw [eq]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact miss
      · exact m.avoid i hi v (List.mem_of_mem_erase h)
    · rw [other j h]
      exact m.avoid j hj
  · intro j hj
    by_cases h : j = i
    · subst j
      rw [eq,List.length_cons,List.length_erase_of_mem hy,
        Nat.sub_add_cancel (List.length_pos_of_mem hy),m.size i hi]
    · rw [other j h]
      exact m.size j hj

def Flexible (es : History) (R : List Nat) (t i : Nat) : Prop :=
  0 < room es R t i ∧ room es R t i < R.length - sends es R i

/-- A flexible row always has an unused alternative mark. -/
theorem available (w : Setup es L R t) (m : Allocation es L R t M) (hi : i ∈ L)
    (f : Flexible es R t i) : ∃ x ∈ R, (x,i) ∉ es ∧ x ∉ M i := by
  let p (v : Nat) := decide ((v,i) ∈ es)
  let candidates := R.filter (fun v => !p v)
  have hd : candidates.Nodup := (List.nodup_append.mp w.nd).1.filter _
  have h : sends es R i + candidates.length = R.length := by
    simpa only [sends,candidates,p,List.length_append] using (List.filter_append_perm p R).length_eq
  apply Classical.byContradiction
  intro bad
  have sub : candidates ⊆ M i := by
    intro v hv
    obtain ⟨hr,he⟩ := List.mem_filter.mp hv
    exact Classical.byContradiction (fun no => bad ⟨v,hr,by simpa [p] using he,no⟩)
  have bound := hd.length_le_of_subset sub
  rw [m.size i hi] at bound
  have := f.2
  omega

end RA.Grouped
