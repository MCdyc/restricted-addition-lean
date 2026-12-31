import RestrictedAddition.QuadSaturated

namespace RA.StrictExample
open Pair Grouped

def es : History :=
  [(4,0),(1,2),(3,7),(4,3),(6,4),(5,6),(0,5),(7,0),(1,7),
   (1,6),(3,1),(4,1),(2,7),(2,6),(4,2),(5,4),(3,5),(0,3)]

def V := List.range 8

private def splits : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x::L => (splits L).flatMap fun p => [(x::p.1,p.2),(p.1,x::p.2)]

private theorem split_mem (L : List Nat) (f : Nat → Bool) :
    (L.filter f, L.filter (fun x => !f x)) ∈ splits L := by
  induction L with
  | nil => simp [splits]
  | cons x L ih =>
    rw [splits,List.mem_flatMap]
    refine ⟨_,ih,?_⟩
    cases h : f x <;> simp [h]

set_option maxHeartbeats 4000000 in
private theorem cuts : ∀ p ∈ splits V, p.1 ≠ [] → p.2 ≠ [] →
    (induced es p.1).length + (induced es p.2).length +
      (p.1.map (width p.2 es)).sum < es.length := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem subsets : ∀ p ∈ splits V, ∀ h ∈ [1,2,3,4],
    (induced es p.1).length + (if p.1.length = 7 then 1 else 0) ≤
      unitBound p.1.length h + (if h = 4 then 0 else rowOverflow p.1 (induced es p.1) h) := by
  decide +kernel


private theorem mono (n h : Nat) (large : 4 ≤ h) : unitBound n 4 ≤ unitBound n h := by
  unfold unitBound
  induction List.range n with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem norm {A : List Nat} (nd : A.Nodup) (sub : A ⊆ V) :
    A.Perm (V.filter (fun i => decide (i ∈ A))) := by
  apply (List.perm_ext_iff_of_nodup nd
    (List.filter_sublist.nodup (show V.Nodup from List.nodup_range))).mpr
  intro i
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨sub h,h⟩,And.right⟩

private theorem fee {A B : List Nat} (p : A.Perm B) (fs : History) (h : Nat) :
    rowOverflow A fs h = rowOverflow B fs h := by
  unfold rowOverflow
  rw [(p.map (fun i => width A fs i - h)).sum_nat]
  congr 1
  exact List.map_congr_left fun i _ => by
    rw [show width A fs i = width B fs i from (p.filter _).length_eq]

/-- Every induced history satisfies the overflow estimate. Dropping any
    single vertex makes the inequality strict at every threshold. -/
theorem restricted {A : List Nat} {h : Nat} (nd : A.Nodup) (sub : A ⊆ V) (pos : 0 < h) :
    (induced es A).length + (if A.length = 7 then 1 else 0) ≤
      unitBound A.length h + rowOverflow A (induced es A) h := by
  have p := norm nd sub
  have check := subsets _ (split_mem V (fun i => decide (i ∈ A)))
  rw [fee p,Quad.induced_perm es p,p.length_eq]
  by_cases large : 4 ≤ h
  · have aux := check 4 (by decide)
    rw [ite_eq_left rfl,Nat.add_zero] at aux
    exact Nat.le_trans aux (Nat.le_trans (mono _ _ large) (Nat.le_add_right _ _))
  · have aux := check h (by simp; omega)
    rw [ite_eq_right (by omega : h ≠ 4)] at aux
    exact aux

theorem single (i : Nat) (hi : i ∈ V) (h : Nat) (pos : 0 < h) :
    (induced es (V.erase i)).length <
      unitBound 7 h + rowOverflow (V.erase i) (induced es (V.erase i)) h := by
  have nd : V.Nodup := List.nodup_range
  have ub := restricted (nd.erase i) List.erase_subset pos
  rw [List.length_erase_of_mem hi,show V.length - 1 = 7 from rfl,ite_eq_left rfl] at ub
  exact ub

theorem strict_cut {X Y : List Nat} (p : (Y++X).Perm V) (hx : X ≠ []) (hy : Y ≠ []) :
    (induced es X).length + (induced es Y).length +
      (X.map (width Y es)).sum < es.length := by
  have vn : V.Nodup := List.nodup_range
  obtain ⟨yn,xn,dis⟩ := List.nodup_append.mp (p.symm.nodup vn)
  let f := fun i => decide (i ∈ X)
  have a : X.Perm (V.filter f) := norm xn (fun _ e => p.subset (List.mem_append_right _ e))
  have b : Y.Perm (V.filter (fun i => !f i)) := by
    apply (List.perm_ext_iff_of_nodup yn (List.filter_sublist.nodup vn)).mpr
    intro i
    simp only [List.mem_filter,← p.mem_iff,List.mem_append,f,Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨fun m => ⟨.inl m,fun z => dis _ m _ z rfl⟩,fun m => m.1.resolve_right m.2⟩
  have cut := cuts _ (split_mem V f)
  have ax : 0 < (V.filter f).length := a.length_eq ▸ List.length_pos_iff.mpr hx
  have by' : 0 < (V.filter (fun i => !f i)).length := b.length_eq ▸ List.length_pos_iff.mpr hy
  have r := cut (List.length_pos_iff.mp ax) (List.length_pos_iff.mp by')
  have eq : width Y es = width (V.filter (fun i => !f i)) es :=
    funext fun i => (b.filter _).length_eq
  rw [Quad.induced_perm es a,Quad.induced_perm es b,(a.map _).sum_nat,eq]
  exact r

theorem properties :
    inside V es ∧ fresh es ∧ es.length = 18 ∧ es.length = unitBound 8 4 ∧
    (∀ i ∈ V, width V es i = 4) ∧ rowOverflow V es 4 = 0 ∧
    exceptions 8 es = [0,1,2,3,4,5] ∧ indirect es (exceptions 8 es) = 3 ∧
    (∀ x ∈ V, ∀ y ∈ V, (x,y) ∉ es → (y,x) ∉ es → reaches x y es.reverse = true) := by
  unfold inside fresh
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end RA.StrictExample
