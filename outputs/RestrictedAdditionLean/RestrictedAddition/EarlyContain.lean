import RestrictedAddition.EarlyNum

namespace RA.Early
open Gate Pair Grouped
variable {es ab bc ca : History} {L : List Nat} {a b c t u v : Nat}

theorem contain (d : Data es L a b c t ab bc ca)
    (s : Score es L a b c t) (k : Basic es L a b c t) (m : Times es L a b c t ab bc ca)
    (rb : Rich es L t b u) (rc : Rich es L t c v)
    {y z : Nat} (hy : y ∈ L) (hz : z ∈ L)
    (yu : rank L u ≤ rank L y) (yv : rank L y < rank L v) (zv : rank L v ≤ rank L z)
    (ya : D es a y) (za : D es a z)
    (earlyA : ∀ i ∈ L, (i,a) ∈ ab → rank L i < rank L v)
    (ab0 : ∀ i ∈ L, H es L t a i → ¬H es L t b i)
    (transfer : ∀ i ∈ L, D es c i → Zone es L a i ∨ D es a i) :
    ∀ i ∈ L, D es c i → J es L t a i := by
  intro x hx hd
  rcases transfer x hx hd with hxa | known
  case inr => exact .inr known
  by_cases low : Low es L t x
  · exact .inl ⟨low,k.avoid a (by simp) x hx hxa⟩
  exfalso
  obtain ⟨q,hq,⟨qa,high⟩,first⟩ := earliest (P:=H es L t a) hx ⟨hxa,Nat.lt_of_not_ge low⟩
  have qx := first x hx ⟨hxa,Nat.lt_of_not_ge low⟩
  have xv := rc.earlier x hx (.inr hd)
  have qz : rank L q < rank L z := by omega
  have aq := k.avoid a (by simp) q hq qa
  have h2 := k.high2 q hq high a (by simp) aq
  have parent : ∀ i ∈ L, Parents es q i → J es L t a i := by
    intro i hi ip
    exact (k.fromJ a (by simp) q hq qa i hi ip).resolve_left
      fun h => Nat.not_le_of_lt (k.order i hi q hq ip) (first i hi h)
  have nz : ¬ Parents es q z := fun h => Nat.not_le_of_lt (k.order z hz q hq h) (by omega)
  have zj : J es L t a z := .inr za
  have cnt := k.cnt q hq
  have ja := s.ja
  have lge := d.r.large
  have hlt := nlt parent hz zj nz
  have bq : (b,q) ∈ es := by
    apply Classical.byContradiction
    intro miss
    have ne := (List.nodup_append.mp d.r.setup.nd).1
    simp at ne
    have := k.high1 q hq high a (by simp) b (by simp) ne.1.1 aq miss
    omega
  have unique (i : Nat) (hi : i ∈ L) (mem : J es L t a i)
      (prior : rank L q ≤ rank L i) (iz : rank L i < rank L z) : False := by
    let F : Pred := fun j => J es L t a j ∧ j ≠ z
    have s1 := nlt (P:=Parents es q) (Q:=F)
      (fun j hj e => ⟨parent j hj e,fun he => nz (he ▸ e)⟩)
      hi ⟨mem,fun h => Nat.lt_irrefl _ (h ▸ iz)⟩
      (fun e => Nat.not_le_of_lt (k.order i hi q hq e) prior)
    have s2 := nlt (P:=F) (Q:=J es L t a) (fun _ _ h => h.1) hz zj (fun h => h.2 rfl)
    omega
  obtain ⟨l,r,p,eq,hp,_,back⟩ := qa
  have sel : (p,a) ∈ ab := Classical.byContradiction
    fun no => m.la q hq ⟨l,r,p,eq,hp,no,back⟩ bq
  have qp := k.back a (by simp) p hp q hq ⟨l,r,p,eq,hp,rfl,back⟩
  have pv := earlyA p hp sel
  have pa : Zone es L a p := area_parents hp trivial (by rw [eq]; simp)
  by_cases lo : Low es L t p
  · exact unique p hp (.inl ⟨lo,k.avoid a (by simp) p hp pa⟩) qp (by omega)
  have pb := (m.passA p hp sel).resolve_left (fun h =>
    ab0 p hp ⟨pa,Nat.lt_of_not_ge lo⟩ ⟨h,Nat.lt_of_not_ge lo⟩)
  have pu := rb.earlier p hp (.inr pb)
  exact unique y hy (.inr ya) (by omega) (by omega)

end RA.Early
