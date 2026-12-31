import RestrictedAddition.ReducedCore
import RestrictedAddition.OneWayLocal

namespace RA
open Pair Grouped

variable {es : History} {n m k : Nat} {V : List Nat}

private theorem predecessor {x y : Nat}
    (closed : ∀ u v, (u,v) ∈ es → v ∈ V → u ∈ V)
    (hy : y ∈ V) (p : Back es y x) : x ∈ V := by
  induction p with
  | here => exact hy
  | prev e _ ih => exact closed _ _ e ih

private theorem valid (hi : inside (List.range n) es) (V : List Nat) :
    inside V (induced es V) := by
  intro e he
  obtain ⟨m, q⟩ := List.mem_filter.mp he
  exact ⟨(of_decide_eq_true q).1,(of_decide_eq_true q).2,(hi _ m).2.2⟩

private theorem big_cap (hi : inside (List.range n) es) (hf : fresh es)
    (nd : V.Nodup) (le : V.length ≤ m) :
    (induced es V).length ≤ unitBound V.length m + rowOverflow V es m := by
  have eq : unitBound V.length m = unitBound V.length V.length := by
    unfold unitBound
    congr 1
    apply List.map_congr_left
    intro i h
    have := List.mem_range.mp h
    omega
  rw [eq]
  exact Nat.le_trans (pair_bound nd (valid hi V) (hf.sublist List.filter_sublist))
    (Nat.le_add_right _ _)

private theorem narrow_cost (V : List Nat) (es : History) (m : Nat) :
    rowOverflow V (induced es V) m ≤ rowOverflow V es m :=
  MissingHunt.overflow_mono List.filter_sublist _ _

private theorem first_cap (hi : inside (List.range n) es) (hf : fresh es)
    (nd : V.Nodup) (sub : V ⊆ List.range n) :
    (induced es V).length ≤ unitBound V.length 1 + rowOverflow V es 1 := by
  have := overflow_exception_cap nd sub (valid hi V) (hf.sublist List.filter_sublist) (h:=1) (by decide)
  have := narrow_cost V es 1
  simp only [Nat.sub_self,Nat.mul_zero] at *
  omega

private theorem descend {V : List Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (nd : V.Nodup) (sub : V ⊆ List.range n)
    (closed : ∀ x y, (x,y) ∈ forwardOnly es → y ∈ V → x ∈ V)
    (bad : unitBound V.length m + rowOverflow V es m + k < (induced es V).length) :
    ∃ D B, CriticalBlock n m (forwardOnly es) D B ∧
      unitBound B.length (m-D.length) + rowOverflow B (induced es B) (m-D.length) + k <
        (induced es B).length := by
  have big : m < V.length := Nat.lt_of_not_ge fun le =>
    Nat.not_le_of_lt bad (Nat.le_trans (big_cap hi hf nd le) (Nat.le_add_right _ _))
  have ne : V ≠ [] := by intro eq; simp [eq] at big
  obtain ⟨D,B,p,nonempty,order,same⟩ := last_component (forwardOnly es) nd ne
  have dd := p.symm.nodup nd
  obtain ⟨dn,bn,_⟩ := List.nodup_append.mp dd
  have ds : D ⊆ V := fun _ h => p.subset (List.mem_append.mpr (.inl h))
  have all : ∀ x y, (x,y) ∈ forwardOnly es → y ∈ D++B → x ∈ D++B :=
    fun x y e h => p.symm.subset (closed x y e (p.subset h))
  have before : ∀ x y, (x,y) ∈ forwardOnly es → y ∈ D → x ∈ D := by
    intro x y e hy
    exact (List.mem_append.mp (all x y e (List.mem_append.mpr (.inl hy)))).resolve_right
      (fun hx => order _ hx _ hy e)
  have sink (x : Nat) (hx : x ∈ B) (y : Nat) (hy : y ∈ D) (e : (x,y) ∈ es) :
      path y x es := by
    apply Classical.byContradiction
    intro no
    exact order x hx y hy (List.mem_filter.mpr ⟨e,by simp [← Bool.not_eq_true,reaches_spec,no]⟩)
  have loop (e : Edge) (he : e ∈ es) := (hi e he).2.2
  by_cases short : D.length < m-1
  · refine ⟨D,B,⟨dd,fun _ h => sub (p.subset h),nonempty,same,?_,before,all,short,?_⟩,?_⟩
    · intro x hx y eq
      have mem := predecessor all (List.mem_append.mpr (.inr hx)) eq.2
      apply (List.mem_append.mp mem).resolve_left
      intro hy
      exact (List.nodup_append.mp dd).2.2 _ (predecessor before hy eq.1) _ hx rfl
    · rwa [p.length_eq]
    · apply Nat.lt_of_not_ge
      intro bound
      have right := narrow_cost B es (m-D.length)
      have out := OneWay.combine (k:=0) (j:=k) nd hf loop hm p sink
        (big_cap hi hf dn (by omega)) (by rw [Nat.max_eq_right (by omega : 1 ≤ m-D.length)]; omega)
      omega
  · have bs : B ⊆ List.range n :=
      fun _ h => sub (p.subset (List.mem_append.mpr (.inr h)))
    have prev : unitBound D.length m + rowOverflow D es m + k < (induced es D).length := by
      apply Nat.lt_of_not_ge
      intro bound
      have out := OneWay.combine (k:=k) (j:=0) nd hf loop hm p sink bound (by
        rw [Nat.max_eq_left (by omega : m-D.length ≤ 1)]
        exact first_cap hi hf bn bs)
      omega
    exact descend hm hi hf dn (fun _ h => sub (ds h)) before prev
termination_by V.length
decreasing_by
  have eq := p.length_eq
  rw [List.length_append] at eq
  have pos : 0 < B.length := List.length_pos_iff.mpr nonempty
  omega

/-- Only the SCC containing the capacity boundary in the graph of
one-way operations can contribute any excess. Its internal history
contains all operations on that vertex set, including the discarded ones. -/
theorem forward_critical (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (bad : unitBound n m + k < es.length) :
    ∃ D B, CriticalBlock n m (forwardOnly es) D B ∧
      unitBound B.length (m-D.length) + rowOverflow B (induced es B) (m-D.length) + k <
        (induced es B).length := by
  have eq : induced es (List.range n) = es :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true ⟨(hi e he).1,(hi e he).2.1⟩)
  have zero : rowOverflow (List.range n) es m = 0 := by
    have each : (List.range n).map (fun i => width (List.range n) es i - m) =
        (List.range n).map (fun _ => 0) := by
      apply List.map_congr_left
      intro i im
      exact Nat.sub_eq_zero_of_le ((width_spec List.nodup_range hi im).mpr
        (hr i (List.mem_range.mp im)))
    simp [rowOverflow,each,List.map_const',List.sum_replicate_nat]
  apply descend hm hi hf List.nodup_range (List.Subset.refl _)
    (fun _ _ e _ => (hi _ (List.mem_filter.mp e).1).1)
  rwa [List.length_range,eq,zero,Nat.add_zero]

end RA
