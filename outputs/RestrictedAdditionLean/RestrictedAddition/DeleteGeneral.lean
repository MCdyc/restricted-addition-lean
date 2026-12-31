import RestrictedAddition.MinCount

namespace RA.Delete
open Pair Quad

variable {V : List Nat} {es : History} {x h k : Nat}

/-- Objective at a chosen threshold after removing one vertex. -/
def value (V : List Nat) (es : History) (k x : Nat) :=
  unitBound (V.erase x).length k + rowOverflow (V.erase x) (induced es (V.erase x)) k

/-- Spare budget after removing x and choosing threshold k. -/
def slack (V : List Nat) (es : History) (k x : Nat) :=
  value V es k x - (induced es (V.erase x)).length

def total (V : List Nat) (es : History) (k : Nat) :=
  (V.map (slack V es k)).sum

theorem value_bound (nd : V.Nodup) (mini : Minimum (fun _ _ => True) V es)
    (hx : x ∈ V) (pos : 0 < k) :
    (induced es (V.erase x)).length ≤ value V es k x := by
  have len := List.length_erase_of_mem hx
  have := List.length_pos_of_mem hx
  exact mini _ List.erase_subset (by omega) (nd.erase x) k pos trivial

/-- Choose an alternative threshold separately for every deleted vertex. -/
theorem vary (nd : V.Nodup) (mini : Minimum (fun _ _ => True) V es) (choice : Nat → Nat)
    (pos : ∀ x ∈ V, 0 < choice x) (k : Nat) :
    (V.map (fun x => value V es k x - value V es (choice x) x)).sum ≤ total V es k := by
  have step (T : List Nat) (sub : T ⊆ V) :
      (T.map (fun x => value V es k x - value V es (choice x) x)).sum ≤
        (T.map (slack V es k)).sum := by
    induction T with
    | nil => simp
    | cons i T ih =>
      obtain ⟨iv,st⟩ := List.cons_subset.mp sub
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.sub_le_sub_left (value_bound nd mini iv (pos i iv)) _) (ih st)
  exact step V (List.Subset.refl _)

/-- The discrete derivative on a deleted list recovers the gain from
switching to its adjacent threshold. Paths here are recomputed after deletion. -/
theorem adjacent (hx : x ∈ V) (large : 1 < h) (lt : h < V.length) :
    value V es h x + (h-1) = value V es (h-1) x +
      low (V.erase x) (induced es (V.erase x)) (h-1) := by
  have len := List.length_erase_of_mem hx
  have b := threshold_step (B:=V.erase x) (es:=induced es (V.erase x)) (h:=h-1)
    (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at b
  exact b

/-- Aggregate the actual slack on every deletion, at any fixed threshold. -/
theorem identity_bound (nd : V.Nodup) (hi : inside V es)
    (mini : Minimum (fun _ _ => True) V es) (pos : 0 < k) (lt : k < V.length) :
    total V es k + (V.length-2)*es.length + (k-1)*k ≤
      (V.length-2)*(unitBound V.length k + rowOverflow V es k) + (k-1)*low V es k := by
  have all : V.map (fun x => slack V es k x + (induced es (V.erase x)).length) =
      V.map (fun x => unitBound (V.length-1) k +
        rowOverflow (V.erase x) (induced es (V.erase x)) k) := by
    apply List.map_congr_left
    intro i iv
    rw [slack,Nat.sub_add_cancel (value_bound nd mini iv pos)]
    simp only [value,List.length_erase_of_mem iv]
  have eq := congrArg List.sum all
  rw [Grouped.sum_plus,Grouped.sum_plus,drop_edges nd hi,List.map_const',
    List.sum_replicate_nat] at eq
  have inc := MinCount.sum_overflow nd hi pos lt
  have cor := MinCount.correction pos lt
  rw [Nat.mul_add]
  unfold total
  omega

/-- Simultaneous deletion bounds above and below the chosen threshold.
The same bound continues to hold if the excess is larger than one. -/
theorem window {excess : Nat} (nd : V.Nodup) (hi : inside V es)
    (mini : Minimum (fun _ _ => True) V es) (large : 1 < h) (lt : h < V.length)
    (bad : unitBound V.length h + rowOverflow V es h + excess ≤ es.length) :
    total V es h + (V.length-2)*excess + (h-1)*h ≤ (h-1)*low V es h ∧
    total V es (h-1) + (V.length-2)*excess + (V.length-h)*low V es (h-1) ≤
      (V.length-h)*(h-1) := by
  have loss := Nat.mul_le_mul_left (V.length-2) bad
  rw [Nat.mul_add] at loss
  constructor
  · have high := identity_bound nd hi mini (by omega : 0 < h) lt
    omega
  · have below := identity_bound nd hi mini (by omega : 0 < h-1) (by omega)
    have step := threshold_step (es:=es) (B:=V) (h:=h-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at step
    have eq := congrArg (fun n => (V.length-2)*n) step
    rw [Nat.mul_add,Nat.mul_add (V.length-2) (unitBound _ _ + _)] at eq
    have dist (z : Nat) : (V.length-2)*z = (V.length-h)*z + (h-1-1)*z := by
      rw [← Nat.add_mul,show V.length-h+(h-1-1) = V.length-2 by omega]
    rw [dist (h-1),dist (low V es (h-1))] at eq
    omega


/-- If at most five rows have width exactly h, the sum of all
single-deletion slacks at the two adjacent thresholds is at most two. -/
theorem five_total (nd : V.Nodup) (hi : inside V es)
    (mini : Minimum (fun _ _ => True) V es) (large : 4 ≤ h) (far : h+3 ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (five : low V es h ≤ low V es (h-1) + 5) :
    low V es h = h+2 ∧ low V es (h-1) + 3 = h ∧
    2*h ≤ V.length+2 ∧ V.length ≤ 2*h ∧
    total V es h + total V es (h-1) ≤ 2 := by
  obtain ⟨hiB,loB⟩ := window (excess:=1) nd hi mini (by omega : 1 < h) (by omega) bad
  rw [Nat.mul_one] at hiB loB
  have up : h+2 ≤ low V es h := by
    apply Nat.le_of_not_lt
    intro lt
    have bound := Nat.mul_le_mul_left (h-1) (show low V es h ≤ h+1 by omega)
    rw [Nat.mul_succ] at bound
    omega
  have dn : low V es (h-1)+3 ≤ h := by
    apply Nat.le_of_not_lt
    intro lt
    have bound := Nat.mul_le_mul_left (V.length-h) (show h-1 ≤ low V es (h-1)+1 by omega)
    rw [Nat.mul_succ] at bound
    omega
  have a : low V es h = h+2 := by omega
  have b : h-1 = low V es (h-1)+2 := by omega
  rw [a,Nat.mul_succ,Nat.mul_succ _ h] at hiB
  have split := congrArg (fun z => (V.length-h)*z) b
  rw [Nat.mul_succ,Nat.mul_succ _ (low V es (h-1))] at split
  omega

/-- Except for at most two vertex deletions, both thresholds are tight.
This concerns genuine induced histories, with all temporal paths recomputed. -/
theorem five_tight (nd : V.Nodup) (hi : inside V es)
    (mini : Minimum (fun _ _ => True) V es) (large : 4 ≤ h) (far : h+3 ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (five : low V es h ≤ low V es (h-1) + 5) :
    ∃ T : List Nat, T ⊆ V ∧ T.length ≤ 2 ∧ ∀ x ∈ V, x ∉ T →
      value V es h x = (induced es (V.erase x)).length ∧
      value V es (h-1) x = (induced es (V.erase x)).length ∧
      low (V.erase x) (induced es (V.erase x)) (h-1) = h-1 := by
  let p := fun x => decide (0 < slack V es h x + slack V es (h-1) x)
  have count (T : List Nat) :
      (T.filter p).length ≤ (T.map (slack V es h)).sum + (T.map (slack V es (h-1))).sum := by
    induction T with
    | nil => simp
    | cons i T ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,p,decide_eq_true_eq] at ih ⊢
      split <;> (try rw [List.length_cons]) <;> omega
  have le := (five_total nd hi mini large far bad five).2.2.2.2
  refine ⟨V.filter p,List.filter_sublist.subset,Nat.le_trans (count V) le,?_⟩
  intro i iv out
  have no : ¬0 < slack V es h i + slack V es (h-1) i :=
    fun pos => out (List.mem_filter.mpr ⟨iv,decide_eq_true pos⟩)
  have hv := value_bound nd mini iv (by omega : 0 < h)
  have lv := value_bound nd mini iv (by omega : 0 < h-1)
  have eq := adjacent (es:=es) iv (by omega : 1 < h) (by omega)
  unfold slack at no
  omega


/-- A history tight at k with exactly k rows below or at k keeps
equality after every one-vertex deletion at the same threshold. -/
theorem erase_tight (nd : V.Nodup) (hi : inside V es)
    (mini : Minimum (fun _ _ => True) V es) (pos : 0 < k) (lt : k < V.length)
    (tight : unitBound V.length k + rowOverflow V es k = es.length)
    (flat : low V es k = k) (hx : x ∈ V) :
    value V es k x = (induced es (V.erase x)).length := by
  have zero := identity_bound nd hi mini pos lt
  rw [tight,flat,total,((List.perm_cons_erase hx).map _).sum_nat,
    List.map_cons,List.sum_cons] at zero
  have v := value_bound nd mini hx pos
  unfold slack at zero
  omega

/-- In the five-row case, deleting any pair except possibly one
leaves an extremal history at h−1. At least one of the two deleted
vertices must be outside a fixed set of size at most two. -/
theorem five_pairs (nd : V.Nodup) (hi : inside V es)
    (mini : Minimum (fun _ _ => True) V es) (large : 4 ≤ h) (far : h+3 ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (five : low V es h ≤ low V es (h-1) + 5) :
    ∃ T : List Nat, T ⊆ V ∧ T.length ≤ 2 ∧ ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (x ∉ T ∨ y ∉ T) →
      let W := (V.erase x).erase y
      unitBound W.length (h-1) + rowOverflow W (induced es W) (h-1) =
        (induced es W).length := by
  obtain ⟨T,sub,sz,sat⟩ := five_tight nd hi mini large far bad five
  have drop (x y : Nat) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) (out : x ∉ T) :
      let W := (V.erase x).erase y
      unitBound W.length (h-1) + rowOverflow W (induced es W) (h-1) =
        (induced es W).length := by
    have len := List.length_erase_of_mem hx
    have small : Minimum (fun _ _ => True) (V.erase x) (induced es (V.erase x)) := by
      intro Z s l n j p _
      rw [induced_nested es s]
      exact mini Z (s.trans List.erase_subset) (by omega) n j p trivial
    obtain ⟨_,exact',flat⟩ := sat x hx out
    have hxy : y ∈ V.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
    have t := erase_tight (nd.erase x) (inside_induced hi _) small
      (by omega : 0 < h-1) (by omega) exact' flat hxy
    unfold value at t
    rw [induced_nested es List.erase_subset] at t
    exact t
  refine ⟨T,sub,sz,?_⟩
  intro x hx y hy ne out
  rcases out with a | b
  · exact drop x y hx hy ne a
  · dsimp only
    rw [List.erase_comm]
    exact drop y x hy hx ne.symm b

end RA.Delete
