import RestrictedAddition.CriticalBlock
import RestrictedAddition.ClosedCount

namespace RA
open Grouped

variable {n m k : Nat} {es : History}

private theorem back_closed {V : List Nat} {x y : Nat}
    (closed : ∀ u v, (u,v) ∈ es → v ∈ V → u ∈ V)
    (hy : y ∈ V) (p : Back es y x) : x ∈ V := by
  induction p with
  | here => exact hy
  | prev e _ ih => exact closed _ _ e ih

private theorem degrees_capped {V : List Nat}
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (sub : V ⊆ List.range n) :
    (V.map (deg es)).sum ≤ V.length * (m-1) := by
  induction V with
  | nil => simp
  | cons i V ih =>
    obtain ⟨hi',hs⟩ := List.cons_subset.mp sub
    have top : deg es i + 1 ≤ m := (sender_slots hi hf hr (List.mem_range.mp hi')).1
    have rest := ih hs
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- If the prefix already fills all available places, removing the
    final component preserves every unit of excess over the bound. -/
private theorem find_in_closed {V : List Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (nd : V.Nodup) (sub : V ⊆ List.range n)
    (closed : ∀ x y, (x,y) ∈ es → y ∈ V → x ∈ V)
    (bad : unitBound V.length m + k < (V.map (deg es)).sum) :
    ∃ D B, CriticalBlock n m es D B ∧
      unitBound (D++B).length m + k < ((D++B).map (deg es)).sum := by
  have big : m < V.length := by
    apply Nat.lt_of_not_ge
    intro le
    have eq : unitBound V.length m = unitBound V.length V.length := by
      unfold unitBound
      congr 1
      apply List.map_congr_left
      intro i h
      have := List.mem_range.mp h
      omega
    have := closed_count hi hf nd closed
    omega
  have ne : V ≠ [] := by intro eq; simp [eq] at big
  obtain ⟨D,B,p,nonempty,order,same⟩ := last_component es nd ne
  have dd := p.symm.nodup nd
  have ds : D ⊆ V := fun _ h => p.subset (List.mem_append.mpr (.inl h))
  have all : ∀ x y, (x,y) ∈ es → y ∈ D++B → x ∈ D++B :=
    fun x y e h => p.symm.subset (closed x y e (p.subset h))
  have before : ∀ x y, (x,y) ∈ es → y ∈ D → x ∈ D := by
    intro x y e hy
    exact (List.mem_append.mp (all x y e (List.mem_append.mpr (.inl hy)))).resolve_right
      (fun hx => order _ hx _ hy e)
  rw [← p.length_eq,← (p.map (deg es)).sum_nat] at bad
  by_cases short : D.length < m-1
  · refine ⟨D,B,⟨dd,fun _ h => sub (p.subset h),nonempty,same,?_,before,all,short,?_⟩,bad⟩
    · intro x hx y eq
      have mem := back_closed all (List.mem_append.mpr (.inr hx)) eq.2
      apply (List.mem_append.mp mem).resolve_left
      intro hy
      exact (List.nodup_append.mp dd).2.2 _ (back_closed before hy eq.1) _ hx rfl
    · rwa [p.length_eq]
  · have bs : B ⊆ List.range n :=
      fun _ h => sub (p.subset (List.mem_append.mpr (.inr h)))
    have lim := degrees_capped hi hf hr bs
    have sat := Pair.saturated B.length (Nat.le_of_not_gt short)
    rw [Nat.sub_add_cancel hm] at sat
    rw [List.map_append,List.sum_append,List.length_append,sat] at bad
    have prev : unitBound D.length m + k < (D.map (deg es)).sum := by omega
    exact find_in_closed hm hi hf hr (List.nodup_append.mp dd).1
      (fun _ h => sub (ds h)) before prev
termination_by V.length
decreasing_by
  have eq := p.length_eq
  rw [List.length_append] at eq
  have pos : 0 < B.length := List.length_pos_iff.mpr nonempty
  omega

theorem critical_find (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m + k < es.length) :
    ∃ D B, CriticalBlock n m es D B ∧
      unitBound (D++B).length m + k < ((D++B).map (deg es)).sum := by
  apply find_in_closed hm hi hf hr List.nodup_range (List.Subset.refl _)
    (fun x y e _ => (hi _ e).1)
  rw [List.length_range]
  rw [count_senders (n:=n) (fun e he => List.mem_range.mp (hi e he).2.1)] at bad
  exact bad

end RA

