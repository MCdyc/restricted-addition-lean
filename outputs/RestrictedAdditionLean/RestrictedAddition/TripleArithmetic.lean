import RestrictedAddition.RemainingFour

namespace RA.Grouped

variable {R : List Nat} {f g : Nat → Nat} {r : Nat}

private theorem exact_rows (bound : ∀ x ∈ R, f x + 2 ≤ r + g x)
    (eq : (R.map f).sum + 2*R.length = R.length*r + (R.map g).sum) :
    ∀ x ∈ R, f x + 2 = r + g x := by
  induction R with
  | nil => simp
  | cons x T ih =>
    have head := bound x List.mem_cons_self
    have tail := fun y (hy : y ∈ T) => bound y (List.mem_cons_of_mem x hy)
    have sum := list_add_const tail
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at eq
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · exact ih tail (by omega) y mem

/-- Once a row attains the singleton bound, each pair of the remaining
rows must save a unit. Equality after saving one unit leaves at most
one further row beyond the chosen pair. -/
private theorem rest_after_top (nd : R.Nodup) (size : 2 ≤ R.length)
    (bound : ∀ x ∈ R, f x + 2 ≤ r + g x)
    (pair : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → f x + f y + 5 ≤ 2*r + g x + g y) :
    (R.map f).sum + 2*R.length + 1 ≤ R.length*r + (R.map g).sum ∧
    ((R.map f).sum + 2*R.length + 1 = R.length*r + (R.map g).sum → R.length ≤ 3) := by
  match R with
  | [] | [_] => simp at size
  | x::y::T =>
    have ne : x ≠ y := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl h))
    have first := pair x (by simp) y (by simp) ne
    have rest : ∀ z ∈ T, f z + 2 ≤ r + g z :=
      fun z hz => bound z (by simp [hz])
    have sum := list_add_const rest
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro eq
    have full := exact_rows rest (by omega)
    match T with
    | [] | [_] => simp
    | u::v::S =>
      have tail := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      have uv : u ≠ v := fun h => (List.nodup_cons.mp tail).1 (List.mem_cons.mpr (.inl h))
      have bad := pair u (by simp) v (by simp) uv
      have hu := full u (by simp)
      have hv := full v (by simp)
      omega

theorem triple_arithmetic {R : List Nat} {f g : Nat → Nat} {r : Nat}
    (nd : R.Nodup) (len : R.length = r) (large : 3 ≤ r)
    (one : ∀ x ∈ R, f x + 1 ≤ r + g x)
    (two : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → f x + f y + 3 ≤ 2*r + g x + g y)
    (three : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z →
      f x + f y + f z + 6 ≤ 3*r + g x + g y + g z) :
    (R.map f).sum + 2*r ≤ r*r + (R.map g).sum ∧
    ((R.map f).sum + 2*r = r*r + (R.map g).sum →
      (∀ x ∈ R, f x + 2 = r + g x) ∨ r ≤ 4) := by
  by_cases top : ∃ x ∈ R, f x + 1 = r + g x
  · obtain ⟨x,hx,tx⟩ := top
    have perm := List.perm_cons_erase hx
    have sz := perm.length_eq
    rw [List.length_cons,len] at sz
    have rest (y : Nat) (hy : y ∈ R.erase x) : f y + 2 ≤ r + g y := by
      obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hy
      have := two y mem x hx ne
      omega
    have pair (y : Nat) (hy : y ∈ R.erase x) (z : Nat) (hz : z ∈ R.erase x)
        (ne : y ≠ z) : f y + f z + 5 ≤ 2*r + g y + g z := by
      obtain ⟨yx,my⟩ := nd.mem_erase_iff.mp hy
      obtain ⟨zx,mz⟩ := nd.mem_erase_iff.mp hz
      have := three y my z mz x hx ne yx zx
      omega
    obtain ⟨bound,rigid⟩ := rest_after_top (nd.erase x) (by omega) rest pair
    have prod : r*r = (R.erase x).length*r + r := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, ← sz]
    rw [(perm.map f).sum_nat,(perm.map g).sum_nat]
    simp only [List.map_cons,List.sum_cons]
    exact ⟨by omega,fun eq => .inr (by have := rigid (by omega); omega)⟩
  · have bound (x : Nat) (hx : x ∈ R) : f x + 2 ≤ r + g x := by
      have le := one x hx
      have ne : f x + 1 ≠ r + g x := fun h => top ⟨x,hx,h⟩
      omega
    exact ⟨by simpa only [len] using list_add_const bound,
      fun eq => .inl (exact_rows bound (by simpa only [len] using eq))⟩

end RA.Grouped
