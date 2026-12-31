import RestrictedAddition.GroupCost
import RestrictedAddition.GroupRoom
import RestrictedAddition.GroupBound
import RestrictedAddition.GroupOrder
import RestrictedAddition.UniformCheck

namespace RA.Grouped

variable {es : History} {L R A B F : List Nat} {t h : Nat}

private theorem step_tri (s : Nat) :
    unitBound (s+1) (s+1) = unitBound s s + s := by
  rw [diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]

private theorem step_cap (s t : Nat) :
    unitBound (s+1) (t+1) = unitBound s (t+1) + min s t := by
  unfold unitBound
  rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,Nat.add_sub_cancel]

private theorem deg_cap_all (w : Setup es L R t) {v : Nat} (hv : v ∈ R) : deg es v ≤ t := by
  obtain ⟨S,c,sz⟩ := w.cap v (List.mem_append.mpr (.inl hv))
  have nd : (v :: senders v es).Nodup := List.nodup_cons.mpr
    ⟨fun e => (w.hi _ (mem_senders.mp e)).2.2 rfl,senders_nodup w.hf v⟩
  have sub : v :: senders v es ⊆ S := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact c _ (pathRefl _ _)
    · exact c _ (pathOfEdge (mem_senders.mp h))
  have := nd.length_le_of_subset sub
  rw [List.length_cons] at this
  unfold deg
  omega

/-- Clip the triangular increment once the prefix has reached the cap. -/
private theorem block_step (w : Setup es L R t) (p : (A++B++F).Perm R)
    (size : B.length = 1 ∨ B.length = 2) (fit : Fits es L B F A.length h) :
    (B.map (deg es)).sum + unitBound (A++B).length (A++B).length +
      unitBound A.length (t+1) ≤
      B.length*h + unitBound B.length B.length +
      (L.map (credit es L B F A.length t)).sum +
      unitBound A.length A.length + unitBound (A++B).length (t+1) := by
  have g := group_bound w p size fit
  have all (v : Nat) (hv : v ∈ B) := deg_cap_all w
    (p.subset (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hv)))))
  rw [List.length_append]
  match B with
  | [] => simp at size
  | [v] =>
    have hv := all v (by simp)
    have off := fit.1 v (by simp)
    simp only [List.map_singleton,List.sum_singleton,List.length_singleton,
      show unitBound 1 1 = 0 from rfl] at g ⊢
    rw [step_tri A.length,step_cap]
    omega
  | [v,u] =>
    have hv := all v (by simp)
    have hu := all u (by simp)
    have off := fit.1 v (by simp)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.length_cons,List.length_nil,show unitBound 2 2 = 1 from rfl] at g ⊢
    rw [show A.length + (0+1+1) = A.length+1+1 from rfl,
      step_tri (A.length+1),step_tri A.length,step_cap (A.length+1) t,step_cap A.length t]
    omega
  | _::_::_::_ => simp at size


private theorem plan_prefix {s cost : Nat} (w : Setup es L R t)
    (pl : Plan es L s F cost) (eq : A ++ F = R) (sz : s = A.length) :
    (R.map (deg es)).sum + unitBound R.length R.length + unitBound A.length (t+1) +
      (L.map (room es A t)).sum ≤
      (A.map (deg es)).sum + unitBound A.length A.length + unitBound R.length (t+1) +
      (L.map (room es R t)).sum + cost := by
  induction pl generalizing A with
  | nil =>
    rw [List.append_nil] at eq
    subst R
    omega
  | @step s h cost B F size fit _ ih =>
    subst s
    have e : A++B++F = R := by rw [List.append_assoc,eq]
    have p : (A++B++F).Perm R := by rw [e]
    have one := block_step w p size fit
    have two := room_step w p
    have rest := ih (A:=A++B) e List.length_append.symm
    rw [List.map_append,List.sum_append] at rest
    omega

theorem plan_bound {cost : Nat} (w : Setup es L R t) (pl : Plan es L 0 R cost) :
    ((R++L).map (deg es)).sum + unitBound R.length R.length ≤
      unitBound (R.length+L.length) (t+1) + cost := by
  have p := plan_prefix (A:=[]) w pl rfl rfl
  have a := room_finish_all w
  simp only [List.map_nil,List.sum_nil,List.length_nil,show unitBound 0 0 = 0 from rfl] at p
  rw [List.map_append,List.sum_append]
  omega

end RA.Grouped
