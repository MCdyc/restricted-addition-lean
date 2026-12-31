import RestrictedAddition.QuadMatching

namespace RA.Quad
open Pair Gate Grouped

variable {es : History} {V R L : List Nat} {h a b x y : Nat}

/-- Number of labels which the sender has and the recipient lacks. -/
def extra (V : List Nat) (es : History) (a b : Nat) : Nat :=
  (V.filter (fun x => reaches x a es && !reaches x b es)).length

/-- Conditions on the original history for appending one transfer.
Only exceptional parents must also be direct parents of the recipient.
There is room for any number of new labels up to the threshold, plus one. -/
structure CanAdd (V : List Nat) (es : History) (R : List Nat) (h a b : Nat) : Prop where
  ha : a ∈ R
  hb : b ∈ R
  ne : a ≠ b
  ab : (a,b) ∉ es
  ba : (b,a) ∉ es
  carry : ∀ x ∈ R, (x,a) ∈ es → (x,b) ∈ es
  room : extra V es a b ≤ h - width V es b + 1

theorem path_last : path x y (es ++ [(a,b)]) ↔
    path x y es ∨ (y = b ∧ path x a es) := by
  induction es generalizing x with
  | nil => simp [path,eq_comm,and_comm]
  | cons e es ih =>
    simp only [List.cons_append,path,ih]
    grind

theorem width_last : width V (es ++ [(a,b)]) b = width V es b + extra V es a b := by
  unfold width extra
  induction V with
  | nil => simp
  | cons x xs ih =>
    have eq : reaches x b (es ++ [(a,b)]) = (reaches x b es || reaches x a es) := by
      apply Bool.eq_iff_iff.mpr
      simp [reaches_spec,path_last]
    cases hb : reaches x b es <;> cases ha : reaches x a es <;>
      simp [eq,hb,ha,ih] <;> omega

theorem width_other (ne : y ≠ b) : width V (es ++ [(a,b)]) y = width V es y := by
  unfold width
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [reaches_spec,path_last,ne]

/-- A sufficient special case requiring no numerical test. -/
theorem CanAdd.of_subset (w : ClearFour V es R L)
    (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b) (ab : (a,b) ∉ es) (ba : (b,a) ∉ es)
    (inc : ∀ x ∈ V, x ≠ a → path x a es → path x b es) :
    CanAdd V es R h a b := by
  refine ⟨ha,hb,ne,ab,ba,?_,?_⟩
  · intro i hi ia
    have ib : i ≠ b := fun e => ba (e ▸ ia)
    exact w.cl i hi b hb ib
      (inc i (w.p.subset (List.mem_append_left _ hi)) (w.hi _ ia).2.2 (pathOfEdge ia))
  · let p := fun x => reaches x a es && !reaches x b es
    have sub : V.filter p ⊆ [a] := by
      intro i hi
      obtain ⟨iv,hp⟩ := List.mem_filter.mp hi
      simp only [p,Bool.and_eq_true,Bool.not_eq_true',reaches_spec] at hp
      apply List.mem_singleton.mpr
      exact Classical.byContradiction fun e => Bool.noConfusion
        (hp.2.symm.trans ((reaches_spec i b es).mpr (inc i iv e hp.1)))
    have nd : (V.filter p).Nodup := w.nd.filter p
    have le : extra V es a b ≤ 1 := nd.length_le_of_subset sub
    omega

theorem CanAdd.clear (e : CanAdd V es R h a b) (w : ClearFour V es R L) :
    ClearFour V (es ++ [(a,b)]) R L := by
  have dis := (List.nodup_append.mp (w.p.symm.nodup w.nd)).2.2
  refine ⟨w.nd,?_,?_,w.p,?_,?_,w.four⟩
  · intro f hf
    rcases List.mem_append.mp hf with m | m
    · exact w.hi _ m
    have eq := List.mem_singleton.mp m
    subst f
    exact ⟨w.p.subset (List.mem_append_left _ e.ha),w.p.subset (List.mem_append_left _ e.hb),e.ne⟩
  · refine List.pairwise_append.mpr ⟨w.hf,by simp,?_⟩
    intro f hf g hg
    have eq := List.mem_singleton.mp hg
    subst g
    exact ⟨fun h => e.ab (h ▸ hf),fun h => e.ba ((show f = (b,a) from h) ▸ hf)⟩
  · intro x y hy ne hp
    have avoid : y ≠ b := fun eq => dis b e.hb y hy eq.symm
    exact List.mem_append_left _ (w.hc x y hy ne
      ((path_last.mp hp).resolve_right (fun h => avoid h.1)))
  · intro x hx y hy ne hp
    rcases path_last.mp hp with old | ⟨rfl,xa⟩
    · exact List.mem_append_left _ (w.cl _ hx _ hy ne old)
    by_cases eq : x = a
    · subst x
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (e.carry x hx (w.cl _ hx _ e.ha eq xa))

theorem CanAdd.count (e : CanAdd V es R h a b) :
    (induced (es ++ [(a,b)]) R).length = (induced es R).length + 1 := by
  simp [induced,List.filter_append,e.ha,e.hb]

theorem CanAdd.cost (e : CanAdd V es R h a b) (w : ClearFour V es R L) :
    rowOverflow V (es ++ [(a,b)]) h ≤ rowOverflow V es h + 1 := by
  have bv : b ∈ V := w.p.subset (List.mem_append_left _ e.hb)
  let f := fun i => width V (es ++ [(a,b)]) i - h
  let g := fun i => width V es i - h
  have same : (V.erase b).map f = (V.erase b).map g := by
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ b := fun eq => w.nd.not_mem_erase (eq ▸ hi)
    simp only [f,g,width_other ne]
  change (V.map f).sum ≤ (V.map g).sum + 1
  have p := List.perm_cons_erase bv
  rw [(p.map f).sum_nat,(p.map g).sum_nat,List.map_cons,List.map_cons,same,
    List.sum_cons,List.sum_cons]
  have le := e.room
  simp only [f,g,width_last]
  omega

theorem CanAdd.extend (e : CanAdd V es R h a b) (w : ClearFour V es R L)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    ClearFour V (es ++ [(a,b)]) R L ∧
    (induced (es ++ [(a,b)]) R).length = (induced es R).length + 1 ∧
    unitBound V.length h + rowOverflow V (es ++ [(a,b)]) h < (es ++ [(a,b)]).length := by
  refine ⟨e.clear w,e.count,?_⟩
  have le := e.cost w
  rw [List.length_append]
  simp only [List.length_cons,List.length_nil]
  omega

end RA.Quad
