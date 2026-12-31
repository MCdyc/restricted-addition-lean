import RestrictedAddition.GeneralSpace

namespace RA.General

variable {R : List Nat} {S T : Space} {v : Nat}

private theorem solve_to (hv : v ∈ R) (cs : Closed R S) (ct : Closed R T)
    (b : S (basis v))
    (pick : ∀ u ∈ R, R.idxOf v < R.idxOf u →
      ∃ y, (S y ∨ T y) ∧ Shape R u y) (n : Nat) :
    ∃ x y, S x ∧ Shape R v x ∧ T y ∧
      ∀ u ∈ R, R.idxOf u < n ∨ R.idxOf u ≤ R.idxOf v → x u + y u = unit R v u := by
  induction n with
  | zero =>
    refine ⟨_,_,b,basis_shape R v,ct.zero,?_⟩
    intro u hu hor
    rw [Rat.add_zero]
    have h := (unit_ok hv).2
    by_cases eq : R.idxOf u = R.idxOf v
    · have e := idx_eq hu hv eq
      rw [e,(basis_shape R v).1,h.1]
    · have lt : R.idxOf u < R.idxOf v := by omega
      rw [(basis_shape R v).2 u hu lt,h.2 u hu lt]
  | succ n ih =>
    obtain ⟨x,y,sx,sh,ty,f⟩ := ih
    by_cases lt : R.idxOf v < n
    · by_cases hit : ∃ a ∈ R, R.idxOf a = n
      · obtain ⟨a,ha,ea⟩ := hit
        obtain ⟨z,mz,sz⟩ := pick a ha (by omega)
        let q := unit R v a - (x a + y a)
        have step (u) (hu : u ∈ R) (ho : R.idxOf u < n+1 ∨ R.idxOf u ≤ R.idxOf v) :
            x u + y u + q * z u = unit R v u := by
          by_cases le : R.idxOf u < n
          · rw [sz.2 u hu (by omega),f u hu (.inl le)]
            grind
          · have eq := idx_eq hu ha (by omega)
            rw [eq,sz.1]
            unfold q
            grind
        rcases mz with sz' | tz
        · refine ⟨_,y,cs.add sx (cs.scale q sz'),⟨?_,?_⟩,ty,?_⟩
          · simp [plus,sm,Rat.add_zero,sh.1,sz.2 v hv (by omega)]
          · intro u hu l
            simp [plus,sm,Rat.add_zero,sh.2 u hu l,sz.2 u hu (by omega)]
          · intro u hu ho
            simp only [plus,sm]
            rw [← step u hu ho]
            grind
        · refine ⟨x,_,sx,sh,ct.add ty (ct.scale q tz),?_⟩
          intro u hu ho
          simp only [plus,sm]
          rw [← step u hu ho]
          grind
      · refine ⟨x,y,sx,sh,ty,?_⟩
        intro u hu ho
        have ne : R.idxOf u ≠ n := fun e => hit ⟨u,hu,e⟩
        exact f u hu (by omega)
    · exact ⟨x,y,sx,sh,ty,fun u hu ho => f u hu (by omega)⟩

theorem solve (hv : v ∈ R) (cs : Closed R S) (ct : Closed R T)
    (b : S (basis v))
    (pick : ∀ u ∈ R, R.idxOf v < R.idxOf u →
      ∃ y, (S y ∨ T y) ∧ Shape R u y) :
    ∃ x, S x ∧ Shape R v x ∧
      ∀ U : Space, Closed R U → (∀ y, T y → U y) → (U x ↔ U (unit R v)) := by
  obtain ⟨x,y,sx,sh,ty,f⟩ := solve_to hv cs ct b pick R.length
  have z : T (plus (unit R v) (sm (-1) (plus x y))) := by
    apply ct.vanish
    intro u hu
    simp only [plus,sm,f u hu (.inl (List.idxOf_lt_length_iff.mpr hu))]
    grind
  refine ⟨x,sx,sh,?_⟩
  intro U cu inc
  constructor
  · intro hx
    have e : unit R v = plus (plus x y) (plus (unit R v) (sm (-1) (plus x y))) := by
      funext u
      simp only [plus,sm]
      grind
    rw [e]
    exact cu.add (cu.add hx (inc y ty)) (inc _ z)
  · intro h
    have e : x = plus (unit R v) (sm (-1) (plus y (plus (unit R v) (sm (-1) (plus x y))))) := by
      funext u
      simp only [plus,sm]
      grind
    rw [e]
    exact cu.add h (cu.scale _ (inc _ (ct.add ty z)))

end RA.General

