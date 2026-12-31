import RestrictedAddition.QuadBound

namespace RA.Quad
open Pair

variable {V : List Nat} {es : History} {h : Nat}

/-- No label can be gained by deleting a vertex. Every row that knew its
label loses at least one, even when there is no direct edge from it. -/
theorem erase_width (nd : V.Nodup) (hi : inside V es)
    {x i : Nat} (hy : i ∈ V.erase x) :
    width (V.erase x) (induced es (V.erase x)) i + (if reaches x i es then 1 else 0)
      ≤ width V es i := by
  obtain ⟨S,cover,size⟩ := (width_spec nd hi (List.erase_subset hy)).mp (Nat.le_refl _)
  let T := (V.erase x).filter (fun z => reaches z i (induced es (V.erase x)))
  have nt : T.Nodup := (nd.erase x).filter _
  have sub : T ⊆ S := by
    intro y hy
    have inc : (induced es (V.erase x)).Sublist es := List.filter_sublist
    exact cover y (pathMono inc ((reaches_spec _ _ _).mp (List.mem_filter.mp hy).2))
  change T.length + _ ≤ _
  split
  · next p =>
    have miss : x ∉ T := fun hx => (nd.mem_erase_iff.mp (List.mem_filter.mp hx).1).1 rfl
    have add : x::T ⊆ S := List.cons_subset.mpr ⟨cover x ((reaches_spec _ _ _).mp p),sub⟩
    exact Nat.le_trans ((List.nodup_cons.mpr ⟨miss,nt⟩).length_le_of_subset add) size
  · exact Nat.le_trans (nt.length_le_of_subset sub) size

private theorem add_charges {x k δ : Nat} (hx : x ∈ V) (p : Nat → Bool)
    (le : ∀ i ∈ V.erase x, width (V.erase x) (induced es (V.erase x)) i - k +
      (if p i then 1 else 0) ≤ width V es i - h + δ) :
    rowOverflow (V.erase x) (induced es (V.erase x)) k +
      ((V.erase x).filter p).length + (width V es x - h) ≤
      rowOverflow V es h + (V.erase x).length * δ := by
  have sum (B : List Nat) (sub : B ⊆ V.erase x) :
      (B.map (fun i => width (V.erase x) (induced es (V.erase x)) i - k)).sum +
        (B.filter p).length ≤ (B.map (fun i => width V es i - h)).sum + B.length * δ := by
    induction B with
    | nil => simp
    | cons y B ih =>
      obtain ⟨hy,hB⟩ := List.cons_subset.mp sub
      have one := le y hy
      have rest := ih hB
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,Nat.succ_mul]
      split <;> rename_i eq <;> simp only [eq,ite_true,List.length_cons] at one ⊢ <;> omega
  have := sum (V.erase x) (List.Subset.refl _)
  unfold rowOverflow
  rw [((List.perm_cons_erase hx).map (fun i => width V es i - h)).sum_nat,
    List.map_cons,List.sum_cons]
  omega

/-- At the original threshold each other overflowing row reached by x
increases the degree required of x by at least one. -/
theorem incident_high (nd : V.Nodup) (hi : inside V es) (pos : 0 < h) (far : h+3 ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (mini : ∀ X : List Nat, X ⊆ V → X.length < V.length → X.Nodup → ∀ k : Nat, 0 < k →
      (induced es X).length ≤ unitBound X.length k + rowOverflow X (induced es X) k)
    (x : Nat) (hx : x ∈ V) :
    h + (induced es (V.erase x)).length + (width V es x - h) +
      ((V.erase x).filter (fun i => decide (h < width V es i) && reaches x i es)).length
        ≤ es.length := by
  have len := List.length_erase_of_mem hx
  have less := mini _ List.erase_subset (by omega) (nd.erase x) h pos
  have step := saturated (t:=h-1) (r:=(V.erase x).length) 1 (by omega)
  rw [Nat.sub_add_cancel pos,show (V.erase x).length + 1 = V.length by omega,
    Nat.one_mul] at step
  have ch := add_charges (es:=es) (h:=h) (k:=h) (δ:=0) hx
    (fun i => decide (h < width V es i) && reaches x i es) (by
      intro i hy
      have w := erase_width nd hi hy
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      by_cases r : reaches x i es = true <;> simp [r] at w ⊢ <;>
        first | omega | split <;> omega)
  rw [Nat.mul_zero] at ch
  omega

/-- The incident edge count dominates both h and the width of the deleted row. -/
theorem incident (nd : V.Nodup) (hi : inside V es) (pos : 0 < h) (far : h+3 ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (mini : ∀ X : List Nat, X ⊆ V → X.length < V.length → X.Nodup → ∀ k : Nat, 0 < k →
      (induced es X).length ≤ unitBound X.length k + rowOverflow X (induced es X) k)
    (x : Nat) (hx : x ∈ V) :
    h + (induced es (V.erase x)).length + (width V es x - h) ≤ es.length := by
  have := incident_high nd hi pos far bad mini x hx
  omega

/-- Using threshold h−1 on the remaining rows charges all rows reached by x
and all rows below h, with each row charged once. -/
theorem incident_drop (nd : V.Nodup) (hi : inside V es) (pos : 1 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (mini : ∀ X : List Nat, X ⊆ V → X.length < V.length → X.Nodup → ∀ k : Nat, 0 < k →
      (induced es X).length ≤ unitBound X.length k + rowOverflow X (induced es X) k)
    (x : Nat) (hx : x ∈ V) :
    1 + (induced es (V.erase x)).length + (width V es x - h) +
      ((V.erase x).filter (fun i => decide (width V es i < h) || reaches x i es)).length
        ≤ es.length := by
  have len := List.length_erase_of_mem hx
  have vpos := List.length_pos_of_mem hx
  have less := mini _ List.erase_subset (by omega) (nd.erase x) (h-1) (by omega)
  have step := bound_step (V.erase x).length (h-2)
  rw [show (V.erase x).length + 1 = V.length by omega,show h-2+2 = h by omega,
    show h-2+1 = h-1 by omega] at step
  have ch := add_charges (es:=es) (h:=h) (k:=h-1) (δ:=1) hx
    (fun i => decide (width V es i < h) || reaches x i es) (by
      intro i hy
      have w := erase_width nd hi hy
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      by_cases r : reaches x i es = true <;> simp [r] at w ⊢ <;>
        first | omega | split <;> omega)
  rw [Nat.mul_one] at ch
  omega

end RA.Quad
