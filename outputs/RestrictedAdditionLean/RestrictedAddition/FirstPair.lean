import RestrictedAddition.QuadMatching

namespace RA.Quad
open Gate Pair Grouped

variable {V R L : List Nat} {es : History} {a b h : Nat}

/-- Every row downstream of b, except b itself, already knows a.
    All reachability tests here are in the original history. -/
def FirstPair (V : List Nat) (es : History) (a b : Nat) : Prop :=
  ∀ i ∈ V, i ≠ b → path b i es → path a i es

theorem FirstPair.old (cover : FirstPair V es a b) {x i : Nat} (hi : i ∈ V)
    (ne : i ≠ b) (p : path x i ((a,b)::es)) : path x i es := by
  rcases p with p | ⟨rfl,p⟩
  · exact p
  · exact cover i hi ne p

/-- On a clear history the temporal hypothesis can be checked separately
    on ordinary rows and distinguished rows using only direct transfers. -/
theorem first_pair_of_edges (w : ClearFour V es R L) (hb : b ∈ R)
    (ord : ∀ i ∈ L, (b,i) ∈ es → (a,i) ∈ es)
    (dist : ∀ i ∈ R, (b,i) ∈ es → (a,i) ∈ es) :
    FirstPair V es a b := by
  intro i hi ib p
  apply pathOfEdge
  rcases List.mem_append.mp (w.p.symm.subset hi) with r | l
  · exact dist i r (w.cl b hb i r ib.symm p)
  · exact ord i l (w.hc b i l ib.symm p)

theorem first_pair_clear (w : ClearFour V es R L) (ha : a ∈ R) (hb : b ∈ R)
    (ne : a ≠ b) (ab : (a,b) ∉ es) (ba : (b,a) ∉ es)
    (cover : FirstPair V es a b) : ClearFour V ((a,b)::es) R L := by
  have fromR : R ⊆ V := fun _ hi => w.p.subset (List.mem_append_left _ hi)
  have fromL : L ⊆ V := fun _ hi => w.p.subset (List.mem_append_right _ hi)
  refine ⟨w.nd,?_,?_,w.p,?_,?_,w.four⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact ⟨fromR ha,fromR hb,ne⟩
    · exact w.hi e old
  · refine List.pairwise_cons.mpr ⟨?_,w.hf⟩
    rintro ⟨x,y⟩ he
    constructor
    · intro eq
      exact ab (eq.symm ▸ he)
    · intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ba he
  · intro x y hy n p
    have yb := (List.nodup_append.mp (w.p.symm.nodup w.nd)).2.2 b hb y hy
    exact List.mem_cons_of_mem _ (w.hc x y hy n (cover.old (fromL hy) yb.symm p))
  · intro x hx y hy n p
    by_cases yb : y = b
    · subst y
      rcases p with p | ⟨rfl,_⟩
      · exact List.mem_cons_of_mem _ (w.cl x hx b hy n p)
      · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (w.cl x hx y hy n (cover.old (fromR hy) yb p))

theorem first_pair_count (es : History) (ha : a ∈ R) (hb : b ∈ R) :
    (induced ((a,b)::es) R).length = (induced es R).length + 1 := by
  simp [induced,ha,hb]

theorem first_pair_overflow (w : ClearFour V es R L) (hb : b ∈ R)
    (cover : FirstPair V es a b) (h : Nat) :
    rowOverflow V ((a,b)::es) h ≤ rowOverflow V es h + 1 := by
  have bv := w.p.subset (List.mem_append_left L hb)
  have at_b : width V ((a,b)::es) b ≤ width V es b + 1 := by
    let S := V.filter (fun x => reaches x b es)
    have sub : V.filter (fun x => reaches x b ((a,b)::es)) ⊆ a::S := by
      intro x hx
      obtain ⟨xv,hp⟩ := List.mem_filter.mp hx
      rcases (reaches_spec _ _ _).mp hp with p | ⟨rfl,_⟩
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨xv,(reaches_spec _ _ _).mpr p⟩)
      · exact List.mem_cons_self
    exact List.Nodup.length_le_of_subset (w.nd.filter _) sub
  have rest : (V.erase b).map (fun i => width V ((a,b)::es) i - h) =
      (V.erase b).map (fun i => width V es i - h) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨ib,iv⟩ := w.nd.mem_erase_iff.mp hi
    have eq : width V ((a,b)::es) i = width V es i := by
      unfold width
      apply congrArg List.length
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      rw [reaches_spec,reaches_spec]
      exact ⟨cover.old iv ib,fun h => .inl h⟩
    rw [eq]
  unfold rowOverflow
  have pm := List.perm_cons_erase bv
  rw [(pm.map (fun i => width V ((a,b)::es) i - h)).sum_nat,
      (pm.map (fun i => width V es i - h)).sum_nat,
      List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,rest]
  omega

/-- Adding a previously unused pair at the start can only increase
    overflow at b, and adds exactly one edge among the specified rows. -/
theorem first_pair (w : ClearFour V es R L) (ha : a ∈ R) (hb : b ∈ R)
    (ne : a ≠ b) (ab : (a,b) ∉ es) (ba : (b,a) ∉ es)
    (cover : FirstPair V es a b) (h : Nat) :
    ClearFour V ((a,b)::es) R L ∧ rowOverflow V ((a,b)::es) h ≤ rowOverflow V es h + 1 ∧
    (induced ((a,b)::es) R).length = (induced es R).length + 1 :=
  ⟨first_pair_clear w ha hb ne ab ba cover,first_pair_overflow w hb cover h,
    first_pair_count es ha hb⟩

theorem first_pair_bad (w : ClearFour V es R L) (ha : a ∈ R) (hb : b ∈ R)
    (ne : a ≠ b) (ab : (a,b) ∉ es) (ba : (b,a) ∉ es)
    (cover : FirstPair V es a b)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    ClearFour V ((a,b)::es) R L ∧
    (induced ((a,b)::es) R).length = (induced es R).length + 1 ∧
    unitBound V.length h + rowOverflow V ((a,b)::es) h < ((a,b)::es).length := by
  obtain ⟨clear,pay,cnt⟩ := first_pair w ha hb ne ab ba cover h
  exact ⟨clear,cnt,by rw [List.length_cons]; omega⟩

end RA.Quad
