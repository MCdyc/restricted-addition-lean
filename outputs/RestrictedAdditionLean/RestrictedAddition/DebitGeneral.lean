import RestrictedAddition.GeneralDebit
import RestrictedAddition.QuadScore

namespace RA.Grouped

variable {es : History} {R B : List Nat} {s : Nat → Nat}

private theorem perm_front {L V : List Nat} (hd : L.Nodup) (hs : L ⊆ V) :
    ∃ U, V.Perm (L ++ U) := by
  induction L generalizing V with
  | nil => exact ⟨V,List.Perm.refl V⟩
  | cons a L ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨U,hU⟩ := ih ht (V:=V.erase a) (by
      intro x hx
      have xa : x ≠ a := by intro e; subst x; contradiction
      exact (List.mem_erase_of_ne xa).mpr (hs (List.mem_cons_of_mem a hx)))
    exact ⟨U,(List.perm_cons_erase (hs List.mem_cons_self)).trans (.cons a hU)⟩

private theorem all_le_one (h : ∀ i ∈ B, s i ≤ 1) : (B.map s).sum ≤ B.length := by
  induction B with
  | nil => simp
  | cons i B ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Tightness on every triple rules out hidden edges in any
    four rows with debit at most one. -/
theorem Charges.low_four (c : Charges es R s) (nd : B.Nodup) (sub : B ⊆ R)
    (four : B.length = 4) (lo : ∀ i ∈ B, s i ≤ 1) : Gate.Clear es B := by
  obtain ⟨A,p⟩ := perm_front nd sub
  intro x hx y hy ne path'
  have pm : ((A++[x]) ++ B.erase x).Perm R := by
    rw [List.append_assoc,List.singleton_append]
    exact ((List.perm_cons_erase hx).symm.append_left A).trans
      (List.perm_append_comm.trans p.symm)
  have len : (B.erase x).length = 3 := by rw [List.length_erase_of_mem hx,four]
  have bound := c.small _ _ pm (by omega)
  have cost := all_le_one (B:=B.erase x) (s:=s) (fun i h => lo i (List.mem_of_mem_erase h))
  rw [len,show unitBound 3 3 = 3 by decide] at bound
  have ey : y ∈ B.erase x := nd.mem_erase_iff.mpr ⟨ne.symm,hy⟩
  have one : unseen es (A++[x]) y ≤ ((B.erase x).map (unseen es (A++[x]))).sum := by
    rw [((List.perm_cons_erase ey).map _).sum_nat,List.map_cons,List.sum_cons]
    exact Nat.le_add_right _ _
  apply Classical.byContradiction
  intro miss
  have pos : 0 < unseen es (A++[x]) y := by
    unfold unseen
    exact List.length_pos_of_mem (a:=x) (List.mem_filter.mpr
      ⟨by simp,by simp [reaches_spec,path',miss]⟩)
  omega

variable {L : List Nat} {t : Nat} {M : Marks}

/-- Each four-element subset of the rows with small debits has
    at most three operations internal to it. -/
theorem low_four_sparse (w : Setup es L R t) (m : Allocation es L R t M)
    (sm : 3 ≤ t) (small : R.length ≤ t+1) (nd : B.Nodup) (sub : B ⊆ R)
    (four : B.length = 4) (lo : ∀ i ∈ B, debit es L R M i ≤ 1) :
    Gate.Clear es B ∧ (Pair.induced es B).length ≤ 3 := by
  have clear := (debit_budget w m sm small).1.low_four nd sub four lo
  obtain ⟨A,p⟩ := perm_front nd sub
  refine ⟨clear,Nat.le_of_not_lt ?_⟩
  intro dense
  have bound := debit_clear w m small (List.perm_append_comm.trans p.symm) clear
    (k:=6) (fun _ _ u cl keep => Quad.pay_four_or_more u cl four (by omega))
  rw [four] at bound
  have := all_le_one lo
  omega


private theorem high_sum (high : ∀ i ∈ B, 2 ≤ s i) : 2 * B.length ≤ (B.map s).sum := by
  induction B with
  | nil => simp
  | cons i B ih =>
    have a := high i List.mem_cons_self
    have b := ih (fun j hj => high j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem debit_floor {A : List Nat} (c : Charges es R s) (nd : R.Nodup)
    (p : (A++B).Perm R) : 2*B.length ≤ (B.map s).sum + max 3 B.length := by
  by_cases big : 3 ≤ B.length
  · obtain ⟨_,nb,_⟩ := List.nodup_append.mp (p.symm.nodup nd)
    have h := triple_average (es:=es) (s:=s) nb big (by
      intro D F perm len
      have px : ((A++D)++F).Perm R := by
        rw [List.append_assoc]
        exact (perm.append_left _).trans p
      have t0 := c.small _ _ px (by omega)
      rw [len, show unitBound 3 3 = 3 by decide] at t0
      have lower : (F.map (unseen es D)).sum ≤ (F.map (unseen es (A++D))).sum := by
        have add : unseen es (A++D) = fun i => unseen es A i + unseen es D i := by
          funext i
          simp [unseen,List.filter_append]
        rw [add,sum_plus]
        omega
      omega)
    rw [Nat.mul_comm B.length (B.length-1)] at h
    have a : B.length ≤ (B.map s).sum := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.le_add_right _ _) h) (by omega)
    omega
  · have bound := c.small A B p (by omega)
    rcases show B.length = 0 ∨ B.length = 1 ∨ B.length = 2 by omega with h | h | h
    · omega
    · omega
    · rw [h,show unitBound 2 2 = 1 by decide] at bound
      omega

/-- The low-debit rows determine the entire loss in the estimate
    from two units per distinguished row. -/
theorem Charges.concentration (c : Charges es R s) (nd : R.Nodup) :
    ∃ D : List Nat, D.Nodup ∧ D ⊆ R ∧ (∀ i ∈ D, s i ≤ 1) ∧
      2*R.length ≤ (R.map s).sum + max 3 D.length := by
  let low := fun i => decide (s i ≤ 1)
  let D := R.filter low
  let A := R.filter (fun i => !low i)
  have p : (A++D).Perm R := List.perm_append_comm.trans (List.filter_append_perm low R)
  have hi : 2*A.length ≤ (A.map s).sum := by
    apply high_sum
    intro i h
    have b : 1 < s i := by simpa [low] using (List.mem_filter.mp h).2
    omega
  refine ⟨D,nd.filter _,List.filter_sublist.subset,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_⟩
  have := debit_floor c nd p
  rw [← p.length_eq,List.length_append,← (p.map s).sum_nat,List.map_append,List.sum_append]
  omega


/-- It is enough to bound the local score of four clear rows by
    seven, i.e. one more than their exact triangular allowance. -/
def FourAllowance (d : Nat) : Prop :=
  ∀ {g : History} {T C : List Nat} {u : Nat}, Setup g T C u → Gate.Clear g C →
    C.length = 4 → 3 ≤ u → d ≤ (Pair.induced g C).length →
      (C.map (deg g)).sum ≤ (T.map (room g C u)).sum + 7

theorem dense_allowance : FourAllowance 4 := by
  intro g T C u w cl len _ more
  have := Quad.pay_four_or_more w cl len more
  omega

variable {V : List Nat} {h d : Nat}

/-- A large excess would force a large subset of the designated
    vertices, every four of which have direct mutual reachabilities
    and fewer than d internal transfers. -/
theorem overflow_concentration (pay : FourAllowance d)
    (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows es L) (large : 3 ≤ V.length) :
    ∃ D : List Nat, D.Nodup ∧ D ⊆ R ∧
      (∀ C : List Nat, C.Nodup → C ⊆ D → C.length = 4 →
        Gate.Clear es C ∧ (Pair.induced es C).length < d) ∧
      es.length + 2*R.length ≤ unitBound V.length h + rowOverflow V es h +
        unitBound R.length R.length + max 3 D.length := by
  obtain ⟨fs,T,u,w,small,sz,⟨tail,eq,no⟩,cost⟩ := pad_any nd hi hf pos p hc
  obtain ⟨M,m⟩ := allocate w
  obtain ⟨c,b⟩ := debit_budget w m (by omega) small
  obtain ⟨D,dn,sub,lo,floor⟩ := c.concentration (List.nodup_append.mp w.nd).1
  refine ⟨D,dn,sub,?_,by omega⟩
  intro C cn cd len
  have cr := cd.trans sub
  have low : ∀ i ∈ C, debit fs T R M i ≤ 1 := fun _ x => lo _ (cd x)
  have cl := c.low_four cn cr len low
  have below : (Pair.induced fs C).length < d := by
    obtain ⟨A,pm⟩ := perm_front cn cr
    apply Nat.lt_of_not_ge
    intro more
    have bound := debit_clear w m small (List.perm_append_comm.trans pm.symm) cl
      (k:=7) (fun _ _ u clear keep => pay u clear len (by omega) (by omega))
    rw [len] at bound
    have lowSum := all_le_one low
    omega
  rw [eq] at cl below
  constructor
  · intro x hx y hy ne xy
    have hit := cl x hx y hy ne (pathMono (List.sublist_append_left _ _) xy)
    exact (List.mem_append.mp hit).resolve_right (no x (p.subset
      (List.mem_append_left _ (cr hx))) y)
  · have inc : (Pair.induced es C).Sublist (Pair.induced (es++tail) C) :=
      List.Sublist.filter _ (List.sublist_append_left _ _)
    exact Nat.lt_of_le_of_lt inc.length_le below


private theorem triangle_two (n : Nat) (large : 2 ≤ n) :
    unitBound n n + 3 = unitBound (n-2) (n-2) + 2*n := by
  have step (i : Nat) : unitBound (i+1) (i+1) = unitBound i i + i := by
    rw [diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]
  have a := step (n-1)
  have b := step (n-2)
  rw [show n-1+1=n by omega] at a
  rw [show n-2+1=n-1 by omega] at b
  omega

/-- If the exception count is r, the excess beyond (r-2 choose 2)
    requires at least that many additional low-debit vertices above
    the first three. -/
theorem excess_subset (pay : FourAllowance d)
    (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows es L) {k : Nat}
    (bad : unitBound V.length h + rowOverflow V es h +
      unitBound (R.length-2) (R.length-2) + k < es.length) :
    ∃ D : List Nat, D.Nodup ∧ D ⊆ R ∧ 4+k ≤ D.length ∧
      (∀ C : List Nat, C.Nodup → C ⊆ D → C.length = 4 →
        Gate.Clear es C ∧ (Pair.induced es C).length < d) := by
  have four := (sparse_of_overflow (k:=0) nd hi hf pos p hc (by omega)).four
  have len := p.length_eq
  rw [List.length_append] at len
  obtain ⟨D,dn,sub,all,cost⟩ := overflow_concentration pay nd hi hf pos p hc (by omega)
  have := triangle_two R.length (by omega)
  exact ⟨D,dn,sub,by omega,all⟩

/-- A one-unit local relaxation for the four-row case suffices for
    the sharper global error term at every number of exceptions. -/
theorem overflow_sharp (pay : FourAllowance 0)
    (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows es L) :
    es.length ≤ unitBound V.length h + rowOverflow V es h +
      unitBound (R.length-2) (R.length-2) := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,dn,_,big,all⟩ := excess_subset pay nd hi hf pos p hc (k:=0) (by omega)
  have no := (all (D.take 4) (dn.take) (List.take_sublist _ _).subset
    (by rw [List.length_take]; omega)).2
  omega

end RA.Grouped
