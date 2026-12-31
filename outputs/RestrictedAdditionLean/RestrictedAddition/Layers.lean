import RestrictedAddition.Equal

namespace RA

/-- Rows whose final expansion contains strictly more than h summands,
counted with multiplicity. -/
def activeRows (V : List Nat) (es : History) (h : Nat) : List Nat :=
  V.filter (fun i => h < run (fun _ => 1) es i)

private theorem received_grows {es : History} {i : Nat} {a : State}
    (ha : ∀ i, 0 < a i) (h : Received i es) : 1 < run a es i := by
  induction es generalizing a with
  | nil => simp [Received] at h
  | cons e es ih =>
    obtain ⟨f,hf,hi⟩ := h
    change 1 < run (step a e) es i
    rcases List.mem_cons.mp hf with rfl | hmem
    · apply Nat.lt_of_lt_of_le _ (run_above _ _ _)
      subst i
      simp only [step, ite_true]
      exact Nat.add_le_add (ha f.1) (ha f.2)
    · exact ih (fun j => Nat.lt_of_lt_of_le (ha j) (run_above a [e] j)) ⟨f,hmem,hi⟩

private theorem first_layer_pivot {V : List Nat} {es : History}
    (hne : V ≠ []) (hi : inside V es) (hf : fresh es) :
    ∃ v ∈ V, (∀ x, ¬ block es x v) ∧
      es.length ≤ (prune v es).length + min (V.length - 1) (activeRows V es 1).length := by
  have grow : ∀ i, Received i es → 1 < run (fun _ => 1) es i :=
    fun _ h => received_grows (fun _ => Nat.zero_lt_one) h
  by_cases ha : ∀ i ∈ V, Received i es
  · obtain ⟨v,hv,hn⟩ := exists_pivot hne hi
    refine ⟨v,hv,hn,?_⟩
    have hr : activeRows V es 1 = V := by
      apply List.filter_eq_self.mpr
      exact fun i h => decide_eq_true (grow i (ha i h))
    rw [hr]
    have := prune_count hv hi hf
    omega
  · obtain ⟨v,hv,hn⟩ : ∃ v ∈ V, ¬ Received v es := by
      apply Classical.byContradiction
      exact fun h => ha (fun i hmem => Classical.byContradiction
        (fun h' => h ⟨i,hmem,h'⟩))
    refine ⟨v,hv,fun x h => hn ⟨(x,v),h.1,rfl⟩,?_⟩
    have hb : es.length ≤ (prune v es).length + (activeRows V es 1).length := by
      apply Nat.le_trans _ (Nat.add_le_add_left (List.length_erase_le (a := v)) _)
      apply prune_charges _ hf
      intro e he
      exact ⟨fun h => False.elim (hn ⟨e,he,h⟩),
        List.mem_filter.mpr ⟨(hi e he).2.1,decide_eq_true (grow _ ⟨e,he,rfl⟩)⟩,
        (hi e he).2.2⟩
    have := prune_count hv hi hf
    omega

private theorem later_layers {V : List Nat} {es : History} {v : Nat}
    (hd : V.Nodup) (hn : ∀ x, ¬ block es x v) {h : Nat} (hh : 0 < h) :
    (activeRows (V.erase v) (prune v es) h).length ≤ (activeRows V es (h+1)).length := by
  have hnd : (activeRows (V.erase v) (prune v es) h).Nodup :=
    List.Pairwise.sublist List.filter_sublist (hd.erase v)
  apply hnd.length_le_of_subset
  intro i hi
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hi
  obtain ⟨hne,hmem⟩ := hd.mem_erase_iff.mp hm
  have hg' : h < run (fun _ => 1) (prune v es) i := of_decide_eq_true hg
  refine List.mem_filter.mpr ⟨hmem,decide_eq_true ?_⟩
  by_cases hr : Received i es
  · have hl := prune_loss hn hr hne
    omega
  · have sub : (prune v es).Sublist es := (cut_structure _ _ _ _).1
    have hr' : ¬ Received i (prune v es) := fun ⟨e,he,eq⟩ => hr ⟨e,sub.subset he,eq⟩
    rw [run_unreceived _ hr'] at hg'
    omega

private theorem sum_mono (V : List Nat) {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) :
    (V.map f).sum ≤ (V.map g).sum := by
  induction V with
  | nil => simp
  | cons i V ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h i) ih

private theorem all_layers {n : Nat} {V : List Nat} {es : History}
    (heq : V.length = n) (hd : V.Nodup) (hi : inside V es) (hf : fresh es) :
    es.length ≤ ((List.range n).map
      (fun j => min (n - (j+1)) (activeRows V es (j+1)).length)).sum := by
  induction n generalizing V es with
  | zero =>
    cases es with
    | nil => exact Nat.zero_le _
    | cons e es =>
      have := List.length_pos_of_mem (hi e List.mem_cons_self).1
      omega
  | succ n ih =>
    have ne : V ≠ [] := by intro h; simp [h] at heq
    obtain ⟨v,hv,hn,hcount⟩ := first_layer_pivot ne hi hf
    obtain ⟨hi',hf'⟩ := prune_structure v hi hf
    have hr : (V.erase v).length = n := by rw [List.length_erase_of_mem hv,heq]; simp
    have small := ih hr (hd.erase v) hi' hf'
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rw [heq,Nat.add_comm] at hcount
    apply Nat.le_trans hcount
    apply Nat.add_le_add (Nat.le_refl _)
    apply Nat.le_trans small
    apply sum_mono
    intro j
    simp only [Function.comp_apply,Nat.succ_eq_add_one]
    have hl := later_layers hd hn (h := j+1) (Nat.succ_pos _)
    omega

/-- Full layer bound for arbitrary histories. The index j denotes layer h = j+1. -/
theorem layers_bound {V : List Nat} {es : History}
    (hd : V.Nodup) (hi : inside V es) (hf : fresh es) :
    es.length ≤ ((List.range (V.length - 1)).map
      (fun j => min (V.length - (j+1)) (activeRows V es (j+1)).length)).sum := by
  have h := all_layers rfl hd hi hf
  cases heq : V.length with
  | zero => simpa [heq] using h
  | succ n =>
    rw [heq, List.range_succ] at h
    simpa using h

end RA
