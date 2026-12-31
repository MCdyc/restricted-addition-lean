import RestrictedAddition.QuadVec

namespace RA.Quad

/-- The inverse of the four-column matrix gives the coefficients
    a, b−3a, c−2b+3a and d−c+b−a. Each omitted column forces its
    coefficient to vanish. -/
private def supported (A B C D : Prop) (x : Vec) : Prop :=
  (¬A → x.a = 0) ∧ (¬B → x.b = 3*x.a) ∧
  (¬C → x.c = 2*x.b - 3*x.a) ∧ (¬D → x.d = x.c - x.b + x.a)

private theorem supported_closed (A B C D : Prop) : Closed (supported A B C D) := by
  constructor
  · simp [supported]
    grind
  · intro x y hx hy
    simp only [supported,add_a,add_b,add_c,add_d] at *
    grind
  · intro q x hx
    simp only [supported,sm] at *
    grind

private theorem coefficients {A B C D : Prop} {x : Vec} (h : flag A B C D x) :
    supported A B C D x := by
  apply h _ (supported_closed A B C D)
  rintro v (⟨ha,rfl⟩ | ⟨hb,rfl⟩ | ⟨hc,rfl⟩ | ⟨hd,rfl⟩)
  · simp [supported,va,ha] <;> grind
  · simp [supported,vb,hb] <;> grind
  · simp [supported,vc,hc] <;> grind
  · simp [supported,vd,hd] <;> grind

private theorem weight {A B C D : Prop} {x : Vec} (h : supported A B C D x) :
    (x.a ≠ 0 → x.b = 0 → x.c = 0 → x.d = 0 →
      4 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) ∧
    (x.b ≠ 0 → x.c = 0 → x.d = 0 → 3 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) ∧
    (x.c ≠ 0 → x.d = 0 → 2 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) ∧
    (x.d ≠ 0 → 1 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) := by
  unfold supported at h
  unfold Tri.bit
  grind

theorem flag_bound {S : Space} {A B C D : Prop}
    (sub : ∀ x, S x → flag A B C D x) :
    (pa S → 4 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) ∧
    (pb S → 3 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) ∧
    (pc S → 2 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) ∧
    (pd S → 1 ≤ Tri.bit A + Tri.bit B + Tri.bit C + Tri.bit D) := by
  have w (x : Vec) (hx : S x) := weight (coefficients (sub x hx))
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,hx,a,b,c,d⟩
    exact (w x hx).1 a b c d
  · rintro ⟨x,hx,b,c,d⟩
    exact (w x hx).2.1 b c d
  · rintro ⟨x,hx,c,d⟩
    exact (w x hx).2.2.1 c d
  · rintro ⟨x,hx,d⟩
    exact (w x hx).2.2.2 d

end RA.Quad

