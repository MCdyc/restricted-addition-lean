import RestrictedAddition.Multiple
import RestrictedAddition.OneRow
import RestrictedAddition.SmallRows
import RestrictedAddition.UniformTwo

namespace RA

/-- Executable form of temporal reachability. -/
def reaches (x y : Nat) : History → Bool
  | [] => decide (x = y)
  | e :: es => reaches x y es || (decide (x = e.1) && reaches e.2 y es)

theorem reaches_spec (x y : Nat) (es : History) : reaches x y es = true ↔ path x y es := by
  induction es generalizing x with
  | nil => simp [reaches,path]
  | cons e es ih => simp [reaches,path,ih]

def sources (n : Nat) (es : History) (y : Nat) : List Nat :=
  (List.range n).filter (fun x => reaches x y es)

theorem path_in_range {n x y : Nat} {es : History} (hi : inside (List.range n) es)
    (hy : y < n) (p : path x y es) : x < n := by
  induction es generalizing x with
  | nil => exact (show x = y from p).symm ▸ hy
  | cons e es ih =>
    rcases p with h | ⟨rfl,_⟩
    · exact ih (fun f hf => hi f (List.mem_cons_of_mem _ hf)) h
    · exact List.mem_range.mp (hi _ List.mem_cons_self).1

theorem sources_spec {n x y : Nat} {es : History} (hi : inside (List.range n) es)
    (hy : y < n) : x ∈ sources n es y ↔ path x y es := by
  simp only [sources,List.mem_filter,List.mem_range,reaches_spec]
  exact ⟨And.right,fun h => ⟨path_in_range hi hy h,h⟩⟩

def checkRows (n m : Nat) (es : History) : Bool :=
  (List.range n).all (fun y => (sources n es y).length ≤ m)

theorem checkRows_spec {n m : Nat} {es : History} (hi : inside (List.range n) es) :
    checkRows n m es = true ↔ RowBound n m es := by
  simp only [checkRows,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h y hy
    exact ⟨_,fun _ p => (sources_spec hi hy).mpr p,h y hy⟩
  · intro h y hy
    obtain ⟨S,hc,hs⟩ := h y hy
    have sub : sources n es y ⊆ S := fun _ hx => hc _ ((sources_spec hi hy).mp hx)
    have nd : (sources n es y).Nodup := List.nodup_range.filter _
    exact Nat.le_trans (nd.length_le_of_subset sub) hs

def regular (n : Nat) (es : History) (y : Nat) : Bool :=
  (sources n es y).all fun x => (x == y) || es.contains (x,y)

def exceptions (n : Nat) (es : History) : List Nat :=
  (List.range n).filter (fun y => !(regular n es y))

theorem regular_spec {n y : Nat} {es : History} (hi : inside (List.range n) es)
    (hy : y < n) :
    regular n es y = true ↔ ∀ x, x ≠ y → path x y es → (x,y) ∈ es := by
  simp only [regular,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · exact fun h x ne p => (h _ ((sources_spec hi hy).mpr p)).resolve_left ne
  · intro h x hx
    by_cases ne : x = y
    · exact Or.inl ne
    · exact Or.inr (h x ne ((sources_spec hi hy).mp hx))

theorem exceptional_split {n : Nat} {es : History} (hi : inside (List.range n) es) :
    ∃ W, (exceptions n es ++ W).Perm (List.range n) ∧ CleanRows es W := by
  refine ⟨_,List.filter_append_perm (fun y => !(regular n es y)) _,?_⟩
  intro x y h ne p
  obtain ⟨hy,r⟩ := List.mem_filter.mp h
  exact (regular_spec hi (List.mem_range.mp hy)).mp (by simpa using r) x ne p

theorem uniform_six {n m : Nat} {es : History} (hm : 0 < m) (hn : n ≤ 6)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    es.length ≤ unitBound n m := by
  by_cases h : m ≤ 3
  · exact small_rows_three hm h hi hf hr
  · exact uniform_two hm (by omega) hi hf hr

/-- Select the smallest of three independently established upper bounds. -/
theorem uniform_three_bounds {n m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    es.length ≤ unitBound n m +
      min (unitBound (m-1) (m-1)) (min (unitBound (n-m-1) (n-m-1))
        (unitBound (exceptions n es).length (exceptions n es).length)) := by
  obtain ⟨W,hp,hc⟩ := exceptional_split hi
  have := uniform_multi hm hi hf hr hp hc
  have := uniform_gap hm hi hf hr
  have := uniform_complement_gap hm hi hf hr
  omega

theorem at_most_one {n m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (he : (exceptions n es).length ≤ 1) : es.length ≤ unitBound n m := by
  obtain ⟨W,hp,hc⟩ := exceptional_split hi
  have b := uniform_multi hm hi hf hr hp hc
  have zero : unitBound (exceptions n es).length (exceptions n es).length = 0 := by
    have : (exceptions n es).length = 0 ∨ (exceptions n es).length = 1 := by omega
    rcases this with e|e <;> rw [e] <;> rfl
  omega

/-- A kernel-checkable refutation test. Its Boolean result is proved
equivalent to a counterexample in the original definitions. -/
def refutes (n m : Nat) (es : History) : Bool :=
  decide (0 < m) && decide (unitBound n m < es.length) &&
  @decide (inside (List.range n) es) (by unfold inside; infer_instance) &&
  @decide (fresh es) (by unfold fresh; infer_instance) && checkRows n m es

theorem refutes_spec {n m : Nat} {es : History} :
    refutes n m es = true ↔
      0 < m ∧ inside (List.range n) es ∧ fresh es ∧ RowBound n m es ∧
        unitBound n m < es.length := by
  simp only [refutes,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hm,hb⟩,hi⟩,hf⟩,hr⟩
    exact ⟨hm,hi,hf,(checkRows_spec hi).mp hr,hb⟩
  · rintro ⟨hm,hi,hf,hr,hb⟩
    exact ⟨⟨⟨⟨hm,hb⟩,hi⟩,hf⟩,(checkRows_spec hi).mpr hr⟩

theorem disprove {n m : Nat} {es : History} (h : refutes n m es = true) :
    ¬ UniformSet := by
  obtain ⟨hm,hi,hf,hr,hb⟩ := refutes_spec.mp h
  exact fun u => Nat.not_le_of_lt hb (u n m es hm hi hf hr)

end RA
