import RestrictedAddition.Allocation

namespace RA.Grouped
variable {R : List Nat} {f g : Nat → Nat} {r : Nat}

theorem list_add_const (h : ∀ v ∈ R, f v + 2 ≤ r + g v) :
    (R.map f).sum + 2*R.length ≤ R.length*r + (R.map g).sum := by
  induction R with
  | nil => simp
  | cons v R ih =>
    have a := h v List.mem_cons_self
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem split_sum {v : Nat} (hv : v ∈ R) (f : Nat → Nat) (r : Nat) :
    (R.map f).sum = f v + ((R.erase v).map f).sum ∧
    R.length * r = (R.erase v).length * r + r ∧ R.length = (R.erase v).length + 1 := by
  have pf := ((List.perm_cons_erase hv).map f).sum_nat
  have pl := (List.perm_cons_erase hv).length_eq
  rw [List.length_cons] at pl
  rw [List.map_cons,List.sum_cons] at pf
  exact ⟨pf,by rw [pl,Nat.succ_mul],pl⟩

/-- The pair bounds allow only one row to attain the largest value. -/
theorem unique_top (nd : R.Nodup)
    (one : ∀ x ∈ R, f x + 1 ≤ r + g x)
    (two : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → f x + f y + 3 ≤ 2*r + g x + g y) :
    (R.map f).sum + 2*R.length ≤ R.length*r + (R.map g).sum + 1 ∧
    (R.length*r + (R.map g).sum < (R.map f).sum + 2*R.length →
     ∃ v ∈ R, f v + 1 = r + g v ∧ ∀ x ∈ R, x ≠ v → f x + 2 = r + g x) := by
  by_cases top : ∃ v ∈ R, f v + 1 = r + g v
  · obtain ⟨v,hv,eq⟩ := top
    have rest (x : Nat) (hx : x ∈ R.erase v) : f x + 2 ≤ r + g x := by
      obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hx
      have := two x mem v hv ne
      omega
    have total := list_add_const rest
    obtain ⟨pf,pr,pl⟩ := split_sum hv f r
    have pg := (split_sum hv g r).1
    constructor
    · omega
    intro bad
    refine ⟨v,hv,eq,?_⟩
    intro x hx ne
    have xm := nd.mem_erase_iff.mpr ⟨ne,hx⟩
    have le := rest x xm
    have next := list_add_const (R:=(R.erase v).erase x)
      (f:=f) (g:=g) (r:=r) (fun y hy => rest y (List.mem_of_mem_erase hy))
    obtain ⟨pf',pr',pl'⟩ := split_sum xm f r
    have pg' := (split_sum xm g r).1
    omega
  · have n (i : Nat) (hi : i ∈ R) : f i + 2 ≤ r + g i := by
      have := one i hi
      have no : f i + 1 ≠ r + g i := fun e => top ⟨i,hi,e⟩
      omega
    have := list_add_const n
    exact ⟨by omega,fun h => (by omega)⟩

end RA.Grouped
