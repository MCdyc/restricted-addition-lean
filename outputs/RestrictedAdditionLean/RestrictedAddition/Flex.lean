import RestrictedAddition.Rigid
import RestrictedAddition.AllocationSwap

namespace RA.Grouped
variable {es : History} {R L : List Nat} {t i a : Nat} {M : Marks}

/-- At a sharp example the score pattern is forced independently
of all choices of marks at ordinary vertices. -/
def Forced (es : History) (L R : List Nat) (t : Nat) : Prop :=
  ∀ N, Allocation es L R t N → ∃ u, Extreme es L R N u

private theorem free_top (w : Setup es L R t) (f : Forced es L R t)
    (m : Allocation es L R t M) (e : Extreme es L R M a)
    (hi : i ∈ L) (pos : 0 < room es R t i) {x : Nat}
    (hx : x ∈ R) (miss : (x,i) ∉ es) (free : x ∉ M i) : x = a := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (M i) (by
    intro em
    rw [← m.size i hi,em] at pos
    contradiction)
  obtain ⟨N,n,_,inc,_⟩ := exchange w m hi hx miss free hy
  obtain ⟨b,eb⟩ := f N n
  apply Classical.byContradiction
  intro ne
  have := e.rest x hx ne
  by_cases h : x = b
  · subst b
    have := eb.top
    omega
  · have := eb.rest x hx h
    omega

theorem flex_limits (w : Setup es L R t) (f : Forced es L R t) (hi : i ∈ L)
    (flex : Flexible es R t i) :
    (∀ x, ¬Exposed es R x) ∧
    (∀ j ∈ L, Flexible es R t j → j = i) ∧
    room es R t i + 1 = R.length - sends es R i := by
  obtain ⟨M,m⟩ := allocate w
  obtain ⟨a,e⟩ := f M m
  obtain ⟨x,hx,miss,free⟩ := available w m hi flex
  have eq := free_top w f m e hi flex.1 hx miss free
  subst x
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (M i) (by
    intro em
    have h := flex.1
    rw [← m.size i hi,em] at h
    contradiction)
  obtain ⟨N,n,_,inc,other⟩ := exchange w m hi hx miss free hy
  obtain ⟨b,eb⟩ := f N n
  have ne : a ≠ b := by
    intro eq
    subst b
    have := e.top
    have := eb.top
    omega
  refine ⟨fun x ex => ne ((e.source x ex).symm.trans (eb.source x ex)),?_,?_⟩
  · intro j hj fl
    apply Classical.byContradiction
    intro ji
    obtain ⟨z,hz,mz,fz⟩ := available w m hj fl
    have first := free_top w f m e hj fl.1 hz mz fz
    have second := free_top w f n eb hj fl.1 hz mz (by rw [other j ji]; exact fz)
    exact ne (first.symm.trans second)
  · let V := R.filter (fun v => !(decide ((v,i) ∈ es)))
    have vn : V.Nodup := (List.nodup_append.mp w.nd).1.filter _
    have total : sends es R i + V.length = R.length := by
      simpa only [sends,V,List.length_append] using
        (List.filter_append_perm (fun v => decide ((v,i) ∈ es)) R).length_eq
    have inc : V ⊆ a :: M i := by
      intro z hz
      obtain ⟨zr,nz⟩ := List.mem_filter.mp hz
      apply List.mem_cons.mpr
      by_cases zM : z ∈ M i
      · exact .inr zM
      exact .inl (free_top w f m e hi flex.1 zr (by simpa using nz) zM)
    have le := vn.length_le_of_subset inc
    rw [List.length_cons,m.size i hi] at le
    have lt := flex.2
    omega

end RA.Grouped
