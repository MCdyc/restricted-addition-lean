import RestrictedAddition.GeneralRoute
import RestrictedAddition.GeneralRank

namespace RA.General
open Pair Grouped Tri

private theorem bit_lower {K X T E : Prop} (k : K → T) (m : X → T) (r : E → ¬ X ∧ T) :
    bit K + bit X - bit T ≤ min (bit X) (bit K - bit E) := by
  classical
  by_cases e : E
  · obtain ⟨nx,t⟩ := r e
    by_cases h : K <;> simp [bit,e,h,nx,t] <;> decide
  by_cases t : T
  · by_cases h : K <;> by_cases x : X <;> simp [bit,e,h,x,t] <;> decide
  · simp [bit,e,t,mt k t,mt m t]


namespace Frame
variable (f : Frame)

def X (r i : Nat) : Prop := Pivot (f.W i) (f.R.idxOf r)

private theorem pivot_bound {i : Nat} (hi : i ∈ f.L) {T : Space}
    (cv : f.covers i T) (kn : f.known i T) (r : Nat) (hr : r ∈ f.R) :
    bit (Knows f.es r i) + bit (f.X r i) - bit (Pivot T (f.R.idxOf r)) ≤
      Quad.value f.es f.L r (f.X r) i := by
  apply bit_lower
  · exact fun h => ⟨_,kn r hr h,(unit_ok hr).1⟩
  · rintro ⟨v,h,l⟩
    exact ⟨v,cv.2 v h,l⟩
  · rintro ⟨nx,j,hj,⟨v,h,l⟩,e⟩
    exact ⟨nx,v,f.safe.edge i hi j hj e T cv.1 cv.2 kn v h,l⟩

private theorem all_pivots {i : Nat} (hi : i ∈ f.L) {T : Space}
    (cv : f.covers i T) (kn : f.known i T) (A : List Nat) (sub : A ⊆ f.R) :
    (A.map (fun r => bit (Knows f.es r i))).sum +
    (A.map (fun r => bit (f.X r i))).sum -
    (A.map (fun r => bit (Pivot T (f.R.idxOf r)))).sum ≤
    (A.map (fun r => Quad.value f.es f.L r (f.X r) i)).sum := by
  induction A with
  | nil => simp
  | cons r A ih =>
    obtain ⟨hr,hs⟩ := List.cons_subset.mp sub
    have h := f.pivot_bound hi cv kn r hr
    have k := ih hs
    simp only [List.map_cons,List.sum_cons]
    omega

theorem pointwise (nd : f.R.Nodup) (ro : ∀ r ∈ f.R, f.route r) (i : Nat) (hi : i ∈ f.L) :
    (f.R.map (fun r => bit (Parents f.es r i))).sum ≤
      (f.R.map (fun r => Quad.value f.es f.L r (f.X r) i)).sum := by
  obtain ⟨T,cl,inc,hd,cost⟩ := enlarge nd (f.wc i) f.es i
  have cv : f.covers i T := ⟨cl,inc⟩
  have h := f.all_pivots hi cv (recover ro hi T cv hd) _ (List.Subset.refl _)
  unfold rank at cost
  unfold X at h ⊢
  omega

end Frame

/-- A sequence of compatible cuts supplies a polynomial marking in every
    degree below the number of distinguished rows. Each sending row imposes
    one distinct root, so only the corresponding available slots are used. -/
theorem algebra {es : History} {L R : List Nat} {t : Nat} (w : Setup es L R t)
    (big : 2 ≤ R.length)
    (links : ∀ u ∈ R, ∀ v ∈ R, R.idxOf u < R.idxOf v → Strong es L u v) :
    ∃ X : Nat → Pred, (∀ v ∈ R, ∀ i ∈ L, X v i → sends es R i ≤ R.idxOf v) ∧
      (∀ i ∈ L, (R.map (fun v => Tri.bit (Parents es v i))).sum ≤
        (R.map (fun v => Quad.value es L v (X v) i)).sum) := by
  let f : Frame := ⟨es,L,R⟩
  have nd := (List.nodup_append.mp w.nd).1
  have ro := Frame.routes (f:=f) w big links
  exact ⟨f.X,fun v _ i hi => f.slots nd i hi (R.idxOf v),f.pointwise nd ro⟩

end RA.General

