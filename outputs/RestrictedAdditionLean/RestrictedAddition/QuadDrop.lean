import RestrictedAddition.QuadBound

namespace RA.Quad

private theorem add_rows (R : List Nat) (f g : Nat → Nat) :
    (R.map (fun i => f i + g i)).sum = (R.map f).sum + (R.map g).sum := by
  induction R with
  | nil => simp
  | cons x R ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem swap_rows (R S : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => (S.map (f x)).sum)).sum =
      (S.map (fun y => (R.map (fun x => f x y)).sum)).sum := by
  induction R with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [add_rows]

/-- Transpose a double sum indexed by distinct vertices. -/
private theorem transpose (V : List Nat) (f : Nat → Nat → Nat) :
    (V.map (fun x => ((V.erase x).map (f x)).sum)).sum =
      (V.map (fun i => ((V.erase i).map (fun x => f x i)).sum)).sum := by
  have eq (g : Nat → Nat → Nat) :
      (V.map (fun i => g i i)).sum + (V.map (fun i => ((V.erase i).map (g i)).sum)).sum =
      (V.map (fun i => (V.map (g i)).sum)).sum := by
    rw [← add_rows]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simpa using ((List.perm_cons_erase hi).map (g i)).sum_nat.symm
  have h := eq f
  rw [swap_rows,← eq (fun x y => f y x)] at h
  exact Nat.add_left_cancel h

private def cost (V : List Nat) (es : History) (h x i : Nat) : Nat :=
  width (V.erase x) (Pair.induced es (V.erase x)) i - (h-1)

variable {V : List Nat} {es : History} {h : Nat}

/-- Account for each possible deletion other than the row itself.
A deleted label that previously reached the row offsets the lower threshold. -/
private theorem drop_row {i : Nat} (nd : V.Nodup) (pos : 0 < h) (far : h+3 ≤ V.length)
    (hi : i ∈ V) :
    ((V.erase i).map (fun x => cost V es h x i)).sum ≤
      (V.length-2)*(width V es i - h) + (if h ≤ width V es i then V.length-h else 0) := by
  let w := width V es i
  let c := if h ≤ w then 1 else 0
  have erase {x : Nat} (hx : x ∈ V) :
      w = width (V.erase x) es i + (if reaches x i es then 1 else 0) := by
    unfold w width
    rw [((List.perm_cons_erase hx).filter (fun j => reaches j i es)).length_eq]
    simp only [List.filter_cons]
    split <;> simp
  have step (x : Nat) (hx : x ∈ V) :
      cost V es h x i + (if reaches x i es then c else 0) ≤ w - h + c := by
    have bound : width (V.erase x) (Pair.induced es (V.erase x)) i ≤
        width (V.erase x) es i := by
      have no : ((V.erase x).filter (fun j => reaches j i (Pair.induced es (V.erase x)))).Nodup :=
        (nd.erase x).filter _
      apply no.length_le_of_subset
      intro y hy
      obtain ⟨mem,r⟩ := List.mem_filter.mp hy
      have inc : (Pair.induced es (V.erase x)).Sublist es := List.filter_sublist
      exact List.mem_filter.mpr ⟨mem,(reaches_spec _ _ _).mpr
        (pathMono inc ((reaches_spec _ _ _).mp r))⟩
    have e := erase hx
    unfold cost c
    by_cases hit : reaches x i es = true <;> by_cases big : h ≤ w <;>
      simp [hit,big] at e ⊢ <;> omega
  have total (T : List Nat) (sub : T ⊆ V) :
      (T.map (fun x => cost V es h x i)).sum + width T es i * c ≤ T.length * (w-h+c) := by
    induction T with
    | nil => simp [width]
    | cons x T ih =>
      have e := step x (sub List.mem_cons_self)
      have m := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      unfold width at m ⊢
      rw [List.filter_cons]
      split <;> simp_all only [ite_true, List.length_cons,Nat.succ_mul] <;> omega
  have sum := total (V.erase i) (fun _ hx => List.mem_of_mem_erase hx)
  have self := erase hi
  simp only [reaches_spec,pathRefl,ite_true] at self
  have len := (List.perm_cons_erase hi).length_eq
  rw [List.length_cons] at len
  have l : (V.erase i).length = (V.length-2)+1 := by omega
  rw [Nat.mul_add,l,Nat.succ_mul] at sum
  change _ ≤ (V.length-2)*(w-h) + (if h ≤ w then V.length-h else 0)
  by_cases big : h ≤ w
  · simp only [c,big,ite_true,Nat.mul_one] at sum ⊢
    omega
  · simp only [c,big,ite_false,Nat.mul_zero] at sum ⊢
    omega

theorem drop_cost (nd : V.Nodup) (pos : 0 < h) (far : h+3 ≤ V.length) :
    (V.map (fun x => rowOverflow (V.erase x) (Pair.induced es (V.erase x)) (h-1))).sum ≤
      (V.length-2)*rowOverflow V es h +
      (V.length-h) * (V.filter (fun i => decide (h ≤ width V es i))).length := by
  change (V.map (fun x => ((V.erase x).map (cost V es h x)).sum)).sum ≤ _
  rw [transpose]
  have total (T : List Nat) (st : T ⊆ V) :
      (T.map (fun i => ((V.erase i).map (fun x => cost V es h x i)).sum)).sum ≤
        (V.length-2)*(T.map (fun i => width V es i-h)).sum +
        (V.length-h)*(T.filter (fun i => decide (h ≤ width V es i))).length := by
    induction T with
    | nil => simp
    | cons i T ih =>
      have row := drop_row (es:=es) nd pos far (st List.mem_cons_self)
      have rest := ih (fun _ h => st (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq,Nat.mul_add]
      split <;> simp_all only [ite_true,ite_false,List.length_cons,Nat.mul_succ] <;> omega
  exact total V (fun _ h => h)

end RA.Quad

