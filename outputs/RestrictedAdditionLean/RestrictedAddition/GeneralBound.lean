import RestrictedAddition.GeneralAlgebra
import RestrictedAddition.GeneralCount
import RestrictedAddition.GeneralCharge
import RestrictedAddition.GeneralExtend
import RestrictedAddition.QuadDense

namespace RA.General
open Pair Grouped Gate

variable {V L R : List Nat} {es : History} {h t : Nat}

def Compatible (es : History) (L R : List Nat) : Prop :=
  ∀ u ∈ R, ∀ v ∈ R, R.idxOf u < R.idxOf v → Strong es L u v

theorem Compatible.caps (links : Compatible es L R) (w : Setup es L R t) :
    ∀ v ∈ R, sends es R v ≤ R.idxOf v := by
  have nd := (List.nodup_append.mp w.nd).1
  have idx : R.map R.idxOf = List.range R.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    exact nd.idxOf_getElem i _
  intro v hv
  let S := R.filter (fun u => decide ((u,v) ∈ es))
  have sub : (S.map R.idxOf).Sublist (List.range R.length) := by
    rw [← idx]
    exact List.filter_sublist.map _
  have incl : S.map R.idxOf ⊆ List.range (R.idxOf v) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ur,e⟩ := List.mem_filter.mp hu
    have edge : (u,v) ∈ es := of_decide_eq_true e
    apply List.mem_range.mpr
    have ne : R.idxOf u ≠ R.idxOf v := by
      intro eq
      have same := List.getElem_idxOf (List.idxOf_lt_length_of_mem ur)
      simp only [eq] at same
      exact (w.hi _ edge).2.2 (same.symm.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)))
    have no : ¬R.idxOf v < R.idxOf u := by
      intro lt
      obtain ⟨_,g,_⟩ := links v hv u ur lt
      exact g.rev edge
    omega
  have le := (List.nodup_range.sublist sub).length_le_of_subset incl
  simpa [List.length_map,S,sends] using le

theorem score (w : Setup es L R t) (big : 2 ≤ R.length)
    (links : Compatible es L R) :
    (R.map (deg es)).sum ≤ (L.map (room es R t)).sum + unitBound R.length R.length := by
  obtain ⟨X,pt,localPay⟩ := algebra w big links
  exact Nat.le_trans (general_count w (links.caps w) localPay)
    (Nat.add_le_add_right (general_charge w big pt) _)

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (links : Compatible es L R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  have big := (sparse_of_overflow (k:=0) nd hi hf pos p hc bad).four
  obtain ⟨_,T,t,w,small,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  have tr : Compatible (es++tail) T R := by
    intro x hx y hy lt
    exact padded nd hi p w ft hx hy (links x hx y hy lt)
  have main := score w (by omega) tr
  have roomBound := room_finish w small
  rw [List.map_append,List.sum_append] at cost
  omega

theorem compatible_of_clear (cl : Gate.Clear es R)
    (pts : ∀ u ∈ R, ∀ v ∈ R, R.idxOf u < R.idxOf v → Points es L u v) :
    Compatible es L R := by
  intro u hu v hv lt
  obtain ⟨l,g⟩ := pts u hu v hv lt
  exact ⟨l,g,g.late (fun q => g.rev (cl v hv u hu (by rintro rfl; omega) q))⟩

end RA.General
