import RestrictedAddition.QuadVec

namespace RA.Quad
open Tri

variable {S : Space}

theorem grow_mem {x : Vec} (v : Vec) (hx : S x) : grow S v x :=
  ⟨x,hx,0,by ext <;> simp [sm,Rat.add_zero]⟩

theorem grow_self (cl : Closed S) (v : Vec) : grow S v v :=
  ⟨0,cl.zero,1,by ext <;> simp [sm,Rat.zero_add]⟩

theorem grow_closed (cl : Closed S) (v : Vec) : Closed (grow S v) := by
  refine ⟨grow_mem v cl.zero,?_,?_⟩
  · rintro _ _ ⟨x,hx,q,rfl⟩ ⟨y,hy,r,rfl⟩
    exact ⟨x+y,cl.add hx hy,q+r,by ext <;> simp only [sm,add_a,add_b,add_c,add_d] <;> grind⟩
  · rintro q _ ⟨x,hx,r,rfl⟩
    exact ⟨sm q x,cl.scale q hx,q*r,by ext <;> simp only [sm,add_a,add_b,add_c,add_d] <;> grind⟩

/-- Cancel the coefficient of v using a vector x outside S. The
coefficient of y stays nonzero, preserving any pivot to the right of x. -/
private theorem eliminate {x y v : Vec} (cl : Closed S) (hx : grow S v x)
    (nx : ¬S x) (hy : grow S v y) :
    ∃ q r : Rat, q ≠ 0 ∧ S (sm q y + sm r x) := by
  obtain ⟨u,hu,q,ex⟩ := hx
  obtain ⟨w,hw,r,ey⟩ := hy
  have nz : q ≠ 0 := by
    intro h
    have e : x = u := by rw [ex,h]; ext <;> simp [sm,Rat.add_zero]
    exact nx (e.symm ▸ hu)
  refine ⟨q,-r,nz,?_⟩
  have eq : sm q y + sm (-r) x = sm q w + sm (-r) u := by
    rw [ex,ey]
    ext <;> simp only [sm,add_a,add_b,add_c,add_d] <;> grind
  rw [eq]
  exact cl.add (cl.scale q hw) (cl.scale (-r) hu)

private theorem old_b {v x : Vec} (cl : Closed S) (hx : grow S v x) (nx : ¬S x)
    (xb : x.b = 0) (xc : x.c = 0) (xd : x.d = 0) : pb (grow S v) → pb S := by
  rintro ⟨y,hy,yb,yc,yd⟩
  obtain ⟨q,r,nq,mem⟩ := eliminate cl hx nx hy
  refine ⟨_,mem,?_⟩
  simp [sm,xb,xc,xd,yc,yd,Rat.add_zero,Rat.mul_eq_zero,nq,yb]

private theorem old_c {v x : Vec} (cl : Closed S) (hx : grow S v x) (nx : ¬S x)
    (xc : x.c = 0) (xd : x.d = 0) : pc (grow S v) → pc S := by
  rintro ⟨y,hy,yc,yd⟩
  obtain ⟨q,r,nq,mem⟩ := eliminate cl hx nx hy
  refine ⟨_,mem,?_⟩
  simp [sm,xc,xd,yd,Rat.add_zero,Rat.mul_eq_zero,nq,yc]

private theorem old_d {v x : Vec} (cl : Closed S) (hx : grow S v x) (nx : ¬S x)
    (xd : x.d = 0) : pd (grow S v) → pd S := by
  rintro ⟨y,hy,yd⟩
  obtain ⟨q,r,nq,mem⟩ := eliminate cl hx nx hy
  refine ⟨_,mem,?_⟩
  simp [sm,xd,Rat.add_zero,Rat.mul_eq_zero,nq,yd]

private theorem bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  grind

private theorem bit_gain (p q : Prop) : bit p ≤ bit q + 1 := by
  unfold bit
  grind

theorem grow_rank (cl : Closed S) (v : Vec) : rank (grow S v) ≤ rank S + 1 := by
  unfold rank
  by_cases a : pa (grow S v) ∧ ¬pa S
  · obtain ⟨⟨x,hx,xa,xb,xc,xd⟩,na⟩ := a
    have nx : ¬S x := fun h => na ⟨x,h,xa,xb,xc,xd⟩
    have ba := bit_gain (pa (grow S v)) (pa S)
    have bb := bit_le (old_b cl hx nx xb xc xd)
    have bc := bit_le (old_c cl hx nx xc xd)
    have bd := bit_le (old_d cl hx nx xd)
    omega
  have ba : bit (pa (grow S v)) ≤ bit (pa S) := bit_le (by grind)
  by_cases b : pb (grow S v) ∧ ¬pb S
  · obtain ⟨⟨x,hx,xb,xc,xd⟩,nb⟩ := b
    have nx : ¬S x := fun h => nb ⟨x,h,xb,xc,xd⟩
    have bb := bit_gain (pb (grow S v)) (pb S)
    have bc := bit_le (old_c cl hx nx xc xd)
    have bd := bit_le (old_d cl hx nx xd)
    omega
  have bb : bit (pb (grow S v)) ≤ bit (pb S) := bit_le (by grind)
  by_cases c : pc (grow S v) ∧ ¬pc S
  · obtain ⟨⟨x,hx,xc,xd⟩,nc⟩ := c
    have nx : ¬S x := fun h => nc ⟨x,h,xc,xd⟩
    have bc := bit_gain (pc (grow S v)) (pc S)
    have bd := bit_le (old_d cl hx nx xd)
    omega
  have bc : bit (pc (grow S v)) ≤ bit (pc S) := bit_le (by grind)
  have bd := bit_gain (pd (grow S v)) (pd S)
  omega

end RA.Quad
