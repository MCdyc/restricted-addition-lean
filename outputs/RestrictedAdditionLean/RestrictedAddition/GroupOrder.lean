import RestrictedAddition.GroupDefs

namespace RA.Grouped

/-- A later group sends neither to the current group nor to its ordinary
    predecessor zone. Each group has one or two exceptional vertices. -/
inductive Ordered (es : History) (L : List Nat) : List Nat → Prop where
  | nil : Ordered es L []
  | step {B F : List Nat} (size : B.length = 1 ∨ B.length = 2)
      (later : ∀ x ∈ F, ∀ i, i ∈ B ∨ (i ∈ L ∧ zone es L B i) → (x,i) ∉ es)
      (rest : Ordered es L F) : Ordered es L (B++F)

private theorem triangle_step (n : Nat) :
    unitBound (n+1) (n+1) = unitBound n n + n := by
  rw [diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]

private theorem triangle_add (r f : Nat) :
    unitBound (r+f) (r+f) = unitBound r r + unitBound f f + f*r := by
  induction f with
  | zero => simp [unitBound]
  | succ f ih =>
    rw [← Nat.add_assoc,triangle_step,triangle_step,ih,Nat.succ_mul]
    omega

private theorem ordered_cost {es : History} {L R : List Nat}
    (o : Ordered es L R) (s : Nat) :
    Plan es L s R (R.length*s + unitBound R.length R.length) := by
  induction o generalizing s with
  | nil =>
    simpa [unitBound] using (Plan.nil (es := es) (L := L) s)
  | @step B F size later _ ih =>
    have none (i : Nat) (hi : i ∈ B ∨ (i ∈ L ∧ zone es L B i)) :
        sends es F i = 0 := by
      unfold sends
      rw [List.filter_eq_nil_iff.mpr (fun x hx eq => later x hx i hi (of_decide_eq_true eq))]
      rfl
    have fit : Fits es L B F s s := by
      constructor
      · intro i hi
        simp [none i (.inl hi)]
      · intro i hi hz
        simp [none i (.inr ⟨hi,hz⟩)]
    have hc := Plan.step size fit (ih (s+B.length))
    rw [List.length_append,triangle_add,Nat.add_mul]
    rw [Nat.mul_add] at hc
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hc

/-- Ordered groups have exactly the triangular cost of the exceptional list. -/
theorem ordered_plan {es : History} {L R : List Nat} (o : Ordered es L R) :
    Plan es L 0 R (unitBound R.length R.length) := by
  simpa using ordered_cost o 0

private theorem induced_perm {es : History} {L T : List Nat} (p : L.Perm T) :
    Pair.induced es L = Pair.induced es T := by
  apply List.filter_congr
  intro e _
  simp [p.mem_iff]

private theorem zone_perm {es : History} {L T B : List Nat} {i : Nat}
    (p : L.Perm T) (h : zone es L B i) : zone es T B i := by
  obtain ⟨v,hv,l,s,a,eq,ha,ht,hb⟩ := h
  rw [induced_perm (p.append_left B)] at eq
  change Back (Pair.induced s L) a i at hb
  rw [induced_perm p] at hb
  exact ⟨v,hv,l,s,a,eq,p.mem_iff.mp ha,ht,hb⟩

/-- Only membership in the ordinary set matters for a plan. -/
theorem plan_perm {es : History} {L T R : List Nat} {s w : Nat}
    (p : L.Perm T) (h : Plan es L s R w) : Plan es T s R w := by
  induction h with
  | nil s => exact .nil s
  | step size fit _ ih =>
    exact .step size ⟨fit.1, fun i hi hz =>
      fit.2 i (p.mem_iff.mpr hi) (zone_perm p.symm hz)⟩ ih

end RA.Grouped

