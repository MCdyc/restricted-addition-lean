import RestrictedAddition.QuadBound

namespace RA.Quad
open Grouped

/-- Under a strict excess, any designation of at most four rows that
leaves all other rows clean must consist of exactly the exceptional rows. -/
theorem actual {n : Nat} {V R L : List Nat} {es : History} {h : Nat}
    (nd : V.Nodup) (sub : V ⊆ List.range n) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L) (four : R.length ≤ 4)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    (exceptions n es).Perm R := by
  obtain ⟨T,q,clean⟩ := split_exceptions nd sub hi
  have lower := (sparse_of_overflow (k:=0) nd hi hf pos q clean bad).four
  have hin : inside (List.range n) es := fun e he =>
    ⟨sub (hi e he).1,sub (hi e he).2.1,(hi e he).2.2⟩
  have inc : exceptions n es ⊆ R := by
    intro x hx
    have xv := q.subset (List.mem_append_left T hx)
    apply (List.mem_append.mp (p.symm.subset xv)).resolve_right
    intro xl
    have reg := (regular_spec hin (List.mem_range.mp (sub xv))).mpr (fun i => hc i x xl)
    have no := (List.mem_filter.mp hx).2
    simp [reg] at no
  have en := (List.nodup_append.mp (q.symm.nodup nd)).1
  have rn := (List.nodup_append.mp (p.symm.nodup nd)).1
  apply (List.perm_ext_iff_of_nodup en rn).mpr
  intro x
  refine ⟨fun h => inc h,?_⟩
  intro xr
  apply Classical.byContradiction
  intro missing
  have larger := List.nodup_cons.mpr ⟨missing,en⟩
  have tooMany := larger.length_le_of_subset (show x :: exceptions n es ⊆ R from
    fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ xr) (fun y => inc y))
  rw [List.length_cons] at tooMany
  omega

/-- In a list of distinct rows, direct transmission of each reachable
off-diagonal label makes every term of the indirect count vanish. -/
theorem indirect_clear {es : History} {R : List Nat} (nd : R.Nodup)
    (cl : Gate.Clear es R) : Grouped.indirect es R = 0 := by
  have each : R.map (fun i => unseen es (R.erase i) i) = R.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    unfold unseen
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have ne : x ≠ i := fun e => nd.not_mem_erase (e ▸ hx)
    simp only [Bool.and_eq_true,reaches_spec,Bool.not_eq_true',decide_eq_false_iff_not]
    exact fun h => h.2 (cl x (List.mem_of_mem_erase hx) i hi ne h.1)
  simp [indirect,each,List.map_const',List.sum_replicate_nat]

end RA.Quad
