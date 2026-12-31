import RestrictedAddition.AllocationBound

namespace RA
open Grouped

private theorem degree_step {D : List Nat} (nd : D.Nodup) (es : History) (x y : Nat) :
    (D.map (deg ((x,y)::es))).sum =
      (D.map (deg es)).sum + if y ∈ D then 1 else 0 := by
  induction D with
  | nil => simp
  | cons z D ih =>
    obtain ⟨hz,hd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih hd]
    by_cases e : y = z
    · subst y
      simp [deg,senders,hz]
      omega
    · simp [deg,senders,e,Nat.add_assoc]

theorem degree_sum_filter {D : List Nat} (nd : D.Nodup) (es : History) :
    (D.map (deg es)).sum = (es.filter (fun e => decide (e.2 ∈ D))).length := by
  induction es with
  | nil =>
    have zero : deg [] = fun _ => 0 := rfl
    simp [zero,List.map_const',List.sum_replicate_nat]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [degree_step nd,ih]
    by_cases hy : y ∈ D <;> simp [hy]

theorem degree_sum_on {V : List Nat} {es : History} (nd : V.Nodup) (hi : inside V es) :
    (V.map (deg es)).sum = es.length := by
  rw [degree_sum_filter nd,List.filter_eq_self.mpr]
  exact fun e he => decide_eq_true (hi e he).2.1

/-- Closure under taking senders ensures that the incoming edges
counted on D are exactly the edges of the induced history. -/
theorem closed_count {D V : List Nat} {es : History}
    (hi : inside V es) (hf : fresh es) (nd : D.Nodup)
    (closed : ∀ x y, (x,y) ∈ es → y ∈ D → x ∈ D) :
    (D.map (deg es)).sum ≤ unitBound D.length D.length := by
  let fs := es.filter (fun e => decide (e.2 ∈ D))
  rw [degree_sum_filter nd]
  apply pair_bound nd _ (hf.sublist (show fs.Sublist es from List.filter_sublist))
  intro ⟨x,y⟩ h
  obtain ⟨edge,ok⟩ := List.mem_filter.mp h
  have hy : y ∈ D := of_decide_eq_true ok
  exact ⟨closed x y edge hy,hy,(hi _ edge).2.2⟩

end RA
