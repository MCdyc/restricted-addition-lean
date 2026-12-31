import RestrictedAddition.PadCost

namespace RA.Realize.Critical
open Grouped

variable {L R : List Nat} {es : History} {t δ : Nat}

private theorem triangular {n : Nat} (nd : L.Nodup) (small : n ≤ L.length) :
    (L.map (fun i => n-1-L.idxOf i)).sum = unitBound n n := by
  have idx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,nd.idxOf_getElem]
  have add : (L.map (fun i => n-1-L.idxOf i)).sum + unitBound L.length n = L.length*(n-1) := by
    unfold unitBound
    rw [← idx,List.map_map]
    simp only [Function.comp_def]
    rw [← sum_plus]
    have eq : L.map (fun i => n-1-L.idxOf i + min (L.idxOf i) (n-1)) =
        L.map (fun _ => n-1) := List.map_congr_left (fun _ _ => by omega)
    rw [eq,List.map_const',List.sum_replicate_nat]
  have := unitBound_identity small
  omega

/-- The padding above its triangular baseline measures missing ordinary
predecessors, capped separately by each row's padding. -/
theorem gap_balance (c : Critical es L R t δ) :
    es.length + (L.map (fun i => min (pad es R t i) (L.idxOf i - ordinary es L i))).sum =
      unitBound (R++L).length (t+1) + δ := by
  have nd := (List.nodup_append.mp c.setup.nd).2.1
  have bound := c.threshold_le
  rw [List.length_append] at bound
  have tri := triangular (n:=t+1-R.length) nd (by omega)
  have split : L.map (pad es R t) = L.map (fun i =>
      (t+1-R.length-1-L.idxOf i) + min (pad es R t i) (L.idxOf i - ordinary es L i)) := by
    apply List.map_congr_left
    intro i hi
    have top : ordinary es L i ≤ L.idxOf i :=
      order_predecessors nd c.setup.ho c.setup.hf hi (fun h => (c.setup.hi _ h).2.2 rfl)
    have sr : sends es R i ≤ R.length := List.length_filter_le _ _
    have eq := degree_parts c.setup i
    unfold pad room
    omega
  have sum := c.pad_balance
  rw [split,sum_plus,tri] at sum
  omega

theorem pad_gap (c : Critical es L R t δ) (ok : es.length ≤ unitBound (R++L).length (t+1)) :
    ∃ i ∈ L, 0 < pad es R t i ∧ ∃ j ∈ L, L.idxOf j < L.idxOf i ∧ (j,i) ∉ es := by
  apply Classical.byContradiction
  intro no
  have nd := (List.nodup_append.mp c.setup.nd).2.1
  have zero : L.map (fun i => min (pad es R t i) (L.idxOf i - ordinary es L i)) =
      L.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    by_cases pos : 0 < pad es R t i
    · have sub : L.take (L.idxOf i) ⊆
          (senders i es).filter (fun j => decide (j ∈ L)) := by
        intro j hj
        have mem := List.mem_of_mem_take hj
        have lt : L.idxOf j < L.idxOf i := by
          obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp hj
          rw [nd.idxOf_getElem]
          omega
        have edge : (j,i) ∈ es :=
          Classical.byContradiction fun missing => no ⟨i,hi,pos,j,mem,lt,missing⟩
        exact List.mem_filter.mpr ⟨mem_senders.mpr edge,decide_eq_true mem⟩
      have le := (nd.sublist (List.take_sublist _ _)).length_le_of_subset sub
      rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length_of_mem hi))] at le
      change L.idxOf i ≤ ordinary es L i at le
      omega
    · omega
  have sum := c.gap_balance
  rw [zero,List.map_const',List.sum_replicate_nat,Nat.mul_zero] at sum
  have := c.pos
  omega

end RA.Realize.Critical
