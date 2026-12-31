import RestrictedAddition.MatchingGap

namespace RA

namespace Gap

private theorem add_unused_pair {a b : Nat} {V : List Nat} {es : History}
    (hi : inside V es) (hf : fresh es) (ha : a ∈ V) (hb : b ∈ V)
    (hne : a ≠ b) (hab : ¬ adj es a b) :
    inside V ((a,b)::es) ∧ fresh ((a,b)::es) := by
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ha,hb,hne⟩
    · exact hi e he
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hf⟩
    intro e he
    constructor
    · intro h
      exact hab (.inl (h.symm ▸ he))
    · intro h
      have eq : (b,a) = e := congrArg Prod.swap h
      exact hab (.inr (eq.symm ▸ he))

/-- Fill absent pairs until all pairs are present. The resulting list M
is a set of exceptions for the original adjacency relation. -/
private theorem exceptions {V : List Nat} {es : History} {q : Nat}
    (hd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (hq : unitBound V.length V.length ≤ es.length + q) :
    ∃ M, inside V M ∧ ExceptPairs V es M ∧ M.length ≤ q := by
  induction q generalizing es with
  | zero =>
    refine ⟨[],by simp [inside],?_,Nat.le_refl _⟩
    exact fun x hx y hy xy _ _ => complete_of_length hd hi hf hq x hx y hy xy
  | succ q ih =>
    by_cases hc : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj es x y
    · exact ⟨[],by simp [inside],fun x hx y hy xy _ _ => hc x hx y hy xy,Nat.zero_le _⟩
    simp only [Classical.not_forall] at hc
    obtain ⟨a,ha,b,hb,ab,hn⟩ := hc
    obtain ⟨hi',hf'⟩ := add_unused_pair hi hf ha hb ab hn
    obtain ⟨M,hiM,hp,hl⟩ := ih hi' hf' (by rw [List.length_cons]; omega)
    refine ⟨(a,b)::M,?_,?_,by rw [List.length_cons]; omega⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨ha,hb,ab⟩
      · exact hiM e he
    · intro x hx y hy xy h₁ h₂
      simp only [List.mem_cons,not_or] at h₁ h₂
      have edge := hp x hx y hy xy h₁.2 h₂.2
      simpa only [adj,List.mem_cons,h₁.1,h₂.1,false_or] using edge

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

private theorem growth (d : Nat) : 4*(d+1) ≤ 2^(d+2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

private theorem two_exceptions {V : List Nat} {es M : History} {m : Nat}
    (hd : V.Nodup) (hr : RowBoundOn V m es) (hc : ExceptPairs V es M)
    (h : m+2 ≤ V.length) : 2 ≤ M.length := by
  match M with
  | [] =>
    have h' := clique_row_bound hd (List.Subset.refl _) hr
      (fun x hx y hy xy => hc x hx y hy xy (by simp) (by simp))
    omega
  | (a,b)::[] =>
    have h' := clique_row_bound (hd.erase a) List.erase_subset hr (by
      intro x hx y hy xy
      obtain ⟨xa,hx⟩ := hd.mem_erase_iff.mp hx
      obtain ⟨ya,hy⟩ := hd.mem_erase_iff.mp hy
      exact hc x hx y hy xy (by simp [xa]) (by simp [ya]))
    rw [List.length_erase] at h'
    split at h' <;> omega
  | _::_::_ => simp

private def avoid (x : Nat) (e : Edge) := decide (e.1 ≠ x ∧ e.2 ≠ x)

private theorem ends_subset {V : List Nat} {M : History} (hi : inside V M) :
    ends M ⊆ V := by
  induction M with
  | nil => simp [ends]
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,_⟩ := hi _ List.mem_cons_self
    exact List.cons_subset.mpr ⟨ha,List.cons_subset.mpr ⟨hb,
      ih (fun e he => hi e (List.mem_cons_of_mem _ he))⟩⟩

private theorem drop_one {x : Nat} {M : History} (hx : x ∈ ends M) :
    (M.filter (avoid x)).length < M.length := by
  induction M with
  | nil => simp [ends] at hx
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    simp only [ends,List.mem_cons] at hx
    rw [List.filter_cons,List.length_cons]
    split
    · next h =>
      simp only [avoid,decide_eq_true_eq] at h
      have k := ih (by grind)
      rw [List.length_cons]
      omega
    · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A repeated endpoint certifies that removing one vertex erases at least
two exceptions. The case of a loop is excluded by inside. -/
private theorem split_cases {V : List Nat} {M : History} (hi : inside V M) :
    (ends M).Nodup ∨ ∃ x ∈ V, (M.filter (avoid x)).length + 2 ≤ M.length := by
  induction M with
  | nil => simp [ends]
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,ab⟩ : a ∈ V ∧ b ∈ V ∧ a ≠ b := hi _ List.mem_cons_self
    rw [List.length_cons]
    by_cases ax : a ∈ ends M
    · right
      refine ⟨a,ha,?_⟩
      have k := drop_one ax
      rw [List.filter_cons,ite_eq_right (by simp [avoid])]
      omega
    by_cases bx : b ∈ ends M
    · right
      refine ⟨b,hb,?_⟩
      have k := drop_one bx
      rw [List.filter_cons,ite_eq_right (by simp [avoid])]
      omega
    rcases ih (fun e he => hi e (List.mem_cons_of_mem _ he)) with h | ⟨x,hx,hk⟩
    · left
      simp [ends,ab,ax,bx,h]
    · right
      refine ⟨x,hx,?_⟩
      rw [List.filter_cons]
      split
      · rw [List.length_cons]; omega
      · omega

private theorem smaller {V : List Nat} {es M : History} {m : Nat} (x : Nat)
    (hd : V.Nodup) (hi : inside V M) (hc : ExceptPairs V es M) (hr : RowBoundOn V m es) :
    inside (V.erase x) (M.filter (avoid x)) ∧
    ExceptPairs (V.erase x) es (M.filter (avoid x)) ∧ RowBoundOn (V.erase x) m es := by
  refine ⟨?_,?_,fun y hy => hr y (List.mem_of_mem_erase hy)⟩
  · intro e he
    obtain ⟨he,h⟩ := List.mem_filter.mp he
    obtain ⟨ha,hb,ab⟩ := hi _ he
    simp only [avoid,decide_eq_true_eq] at h
    exact ⟨(List.mem_erase_of_ne h.1).mpr ha,(List.mem_erase_of_ne h.2).mpr hb,ab⟩
  · intro a ha b hb ab h₁ h₂
    obtain ⟨ax,ha⟩ := hd.mem_erase_iff.mp ha
    obtain ⟨bx,hb⟩ := hd.mem_erase_iff.mp hb
    simp only [List.mem_filter,avoid,decide_eq_true_eq] at h₁ h₂
    exact hc a ha b hb ab (fun h => h₁ ⟨h,ax,bx⟩) (fun h => h₂ ⟨h,bx,ax⟩)

/-- It suffices to count exceptions. Only the vertex list and exception
list shrink during the induction. All paths stay in the original history. -/
theorem count {V : List Nat} {es M : History} {m d : Nat}
    (hd : V.Nodup) (hi : inside V M) (hc : ExceptPairs V es M) (hr : RowBoundOn V m es)
    (h : V.length = m + d + 1) : 2*d+1 ≤ M.length := by
  induction d generalizing V M with
  | zero =>
    cases M with
    | nil =>
      have h' := clique_row_bound hd (List.Subset.refl _) hr
        (fun x hx y hy xy => hc x hx y hy xy (by simp) (by simp))
      omega
    | cons => simp
  | succ d ih =>
    rcases split_cases hi with hM | ⟨x,hx,hk⟩
    · obtain ⟨U,hp⟩ := perm_front hM (ends_subset hi)
      have two := two_exceptions hd hr hc (by omega)
      apply Classical.byContradiction
      intro small
      apply matching_gap hd hp hc hr two
      rw [show V.length-m=d+2 by omega]
      exact Nat.le_trans (by omega) (growth d)
    · obtain ⟨hi',hc',hr'⟩ := smaller x hd hi hc hr
      have bound := ih (hd.erase x) hi' hc' hr' (by rw [List.length_erase_of_mem hx]; omega)
      omega

end Gap

/-- A uniform deficit d forces at least 2d-1 pairs to be absent. -/
theorem row_missing_linear {V : List Nat} {es : History} {m : Nat}
    (hd : V.Nodup) (hi : inside V es) (hf : fresh es) (hr : RowBoundOn V m es) :
    2*(V.length-m)-1 ≤ unitBound V.length V.length - es.length := by
  by_cases h : V.length ≤ m
  · simp [Nat.sub_eq_zero_of_le h]
  obtain ⟨M,hiM,hc,hl⟩ := Gap.exceptions
    (q:=unitBound V.length V.length - es.length) hd hi hf (by omega)
  have bound := Gap.count (d:=V.length-m-1) hd hiM hc hr (by omega)
  omega

theorem uniform_missing_linear {n m : Nat} {es : History}
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    2*(n-m)-1 ≤ unitBound n n - es.length := by
  simpa only [List.length_range] using
    row_missing_linear List.nodup_range hi hf (rowBoundOn_range.mpr hr)


private theorem gap_diag_step (n : Nat) :
    unitBound (n+1) (n+1) = unitBound n n + n := by
  rw [diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]

private theorem gap_cap_step {m n : Nat} (h : m ≤ n) :
    unitBound (n+1) m = unitBound n m + (m-1) := by
  unfold unitBound
  rw [List.range_succ,List.map_append,List.sum_append]
  simp [Nat.min_eq_right (show m-1 ≤ n by omega)]

/-- Subtracting 2d−1 from the number of all pairs leaves an error of
at most (d−1 choose 2) relative to the target, for positive d. -/
theorem complement_identity {m : Nat} (hm : 0 < m) (k : Nat) :
    unitBound (m+k+1) (m+k+1) =
      unitBound (m+k+1) m + (2*k+1) + unitBound k k := by
  induction k with
  | zero =>
    have h0 : unitBound 0 0 = 0 := rfl
    rw [gap_diag_step,gap_cap_step (by omega),h0]
    omega
  | succ k ih =>
    rw [gap_diag_step,gap_cap_step (by omega),gap_diag_step k, show m+k.succ=m+k+1 by omega, ih]
    omega

theorem uniform_complement_gap {n m : Nat} {es : History}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    es.length ≤ unitBound n m + unitBound (n-m-1) (n-m-1) := by
  by_cases h : n ≤ m
  · exact Nat.le_trans (uniform_near hm (by omega) hi hf hr) (Nat.le_add_right _ _)
  have large := uniform_missing_linear hi hf hr
  have eq := complement_identity hm (n-m-1)
  rw [show m+(n-m-1)+1=n by omega] at eq
  omega

end RA
