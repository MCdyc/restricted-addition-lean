import RestrictedAddition.QuadCount
import RestrictedAddition.QuadCharge
import RestrictedAddition.QuadVec

namespace RA.Quad
open Grouped Pair Tri

private theorem bit_lower {K X T E : Prop} (k : K → T) (m : X → T) (r : E → ¬ X ∧ T) :
    bit K + bit X - bit T ≤ min (bit X) (bit K - bit E) := by
  classical
  by_cases e : E
  · obtain ⟨nx,t⟩ := r e
    by_cases h : K <;> simp [bit,e,h,nx,t] <;> decide
  by_cases t : T
  · by_cases h : K <;> by_cases x : X <;> simp [bit,e,h,x,t] <;> decide
  · simp [bit,e,t,mt k t,mt m t]

private theorem pivot_bound {es : History} {L : List Nat} {i a : Nat}
    {S T : Nat → Space} {u : Vec} (lead : Vec → Prop) (hu : lead u)
    (inc : ∀ v, S i v → T i v)
    (cross : ∀ j ∈ L, (i,j) ∈ es → ∀ v, S j v → T i v)
    (known : path i a es → T i u) :
    bit (Knows es a i) + bit (∃ v, S i v ∧ lead v) - bit (∃ v, T i v ∧ lead v) ≤
      value es L a (fun j => ∃ v, S j v ∧ lead v) i := by
  apply bit_lower
  · exact fun h => ⟨u,known h,hu⟩
  · rintro ⟨v,h,l⟩
    exact ⟨v,inc v h,l⟩
  · rintro ⟨nx,j,hj,⟨v,h,l⟩,e⟩
    exact ⟨nx,v,cross j hj e v h,l⟩

/-- Comparing the four pivots before and after enlargement pays for
    incoming edges, including the cost of labels crossing a boundary. -/
theorem quad_pay {es : History} {L : List Nat} {a b c d t : Nat} {S T : Nat → Space}
    (w : Setup es L [a,b,c,d] t)
    (caps : sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
      sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 3)
    (ok : ∀ i ∈ L, (pa (S i) → sends es [a,b,c,d] i ≤ 0) ∧
      (pb (S i) → sends es [a,b,c,d] i ≤ 1) ∧ (pc (S i) → sends es [a,b,c,d] i ≤ 2) ∧
      (pd (S i) → sends es [a,b,c,d] i ≤ 3))
    (inc : ∀ i ∈ L, ∀ v, S i v → T i v)
    (cross : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → ∀ v, S j v → T i v)
    (known : ∀ i ∈ L, (path i a es → T i ea) ∧ (path i b es → T i eb) ∧
      (path i c es → T i ec) ∧ (path i d es → T i ed))
    (cost : ∀ i ∈ L, rank (T i) + bit (Parents es a i) + bit (Parents es b i) +
      bit (Parents es c i) + bit (Parents es d i) ≤ rank (S i) + bit (Knows es a i) +
        bit (Knows es b i) + bit (Knows es c i) + bit (Knows es d i)) :
    deg es a + deg es b + deg es c + deg es d ≤ (L.map (room es [a,b,c,d] t)).sum + 6 := by
  refine Nat.le_trans (quad_count w caps ?_) (Nat.add_le_add_right
    (quad_charge (X:=fun i => pa (S i)) (Y:=fun i => pb (S i)) (Z:=fun i => pc (S i))
      (W:=fun i => pd (S i)) w ok) 6)
  intro i hi
  obtain ⟨ka,kb,kc,kd⟩ := known i hi
  have ha := pivot_bound (S:=S) (T:=T) (u:=ea) (a:=a) (fun x => x.a ≠ 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0)
    (by decide) (inc i hi) (cross i hi) ka
  have hb := pivot_bound (S:=S) (T:=T) (u:=eb) (a:=b) (fun x => x.b ≠ 0 ∧ x.c = 0 ∧ x.d = 0)
    (by decide) (inc i hi) (cross i hi) kb
  have hc := pivot_bound (S:=S) (T:=T) (u:=ec) (a:=c) (fun x => x.c ≠ 0 ∧ x.d = 0)
    (by decide) (inc i hi) (cross i hi) kc
  have hd := pivot_bound (S:=S) (T:=T) (u:=ed) (a:=d) (fun x => x.d ≠ 0)
    (by decide) (inc i hi) (cross i hi) kd
  have h := cost i hi
  unfold rank pa pb pc pd at h
  unfold pa pb pc pd
  omega

end RA.Quad
