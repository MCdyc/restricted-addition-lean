import RestrictedAddition.UniformClique

namespace RA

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

private theorem find_unused_pair {V W : List Nat} {es : History} {m : Nat}
    (hd : W.Nodup) (hs : W ⊆ V) (hr : RowBoundOn V m es) (hl : m < W.length) :
    ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ¬ adj es a b := by
  have hc : ¬ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → adj es x y :=
    fun h => Nat.not_lt.mpr (clique_row_bound hd hs hr h) hl
  simp only [Classical.not_forall] at hc
  obtain ⟨a,ha,b,hb,ab,nab⟩ := hc
  exact ⟨a,ha,b,hb,ab,nab⟩

/-- If all but q+2 pairs were used and every row misses at least q+2
vertices, discard at most q vertices. The remaining graph must be complete
except for two disjoint absent pairs. In particular, q = 0 needs no deletions. -/
theorem two_missing_matching {V : List Nat} {es : History} {m q : Nat}
    (hd : V.Nodup) (hi : inside V es) (hf : fresh es) (hr : RowBoundOn V m es)
    (hm : m + q + 2 ≤ V.length) (hq : unitBound V.length V.length ≤ es.length + 2 + q) :
    ∃ W a b c d U, W.Nodup ∧ W ⊆ V ∧ V.length ≤ W.length + q ∧
      W.Perm (a::b::c::d::U) ∧ ¬ adj es a b ∧ ¬ adj es c d ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)) →
        adj es x y := by
  obtain ⟨a,ha,b,hb,ab,hab⟩ := find_unused_pair hd (List.Subset.refl _) hr (by omega)
  obtain ⟨c,hc,d,hd',cd,hcd⟩ := find_unused_pair (hd.erase a) List.erase_subset hr
    (by rw [List.length_erase_of_mem ha]; omega)
  obtain ⟨ca,hcV⟩ := hd.mem_erase_iff.mp hc
  obtain ⟨da,hdV⟩ := hd.mem_erase_iff.mp hd'
  obtain ⟨hi₁,hf₁⟩ := add_unused_pair hi hf ha hb ab hab
  have hcd' : ¬ adj ((a,b)::es) c d := by simpa [adj,ca,da] using hcd
  obtain ⟨hi₂,hf₂⟩ := add_unused_pair hi₁ hf₁ hcV hdV cd hcd'
  obtain ⟨W,hw,hs,_,hl,complete⟩ := extend_clique (q:=q) hd hi₂ hf₂
    (by simpa using hq) (List.nil_subset V) (by simp)
  have pairs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)) →
      adj es x y := by
    intro x hx y hy xy h
    have h' := complete x hx y hy xy
    simp only [adj,List.mem_cons,Prod.mk.injEq] at h' ⊢
    grind
  -- Even after omitting any one vertex of W, another absent pair is needed.
  have avoid (z : Nat) :
      (a ∈ W ∧ b ∈ W ∧ a ≠ z ∧ b ≠ z) ∨ (c ∈ W ∧ d ∈ W ∧ c ≠ z ∧ d ≠ z) := by
    obtain ⟨x,hx,y,hy,xy,hn⟩ := find_unused_pair (hw.erase z)
      (List.erase_subset.trans hs) hr (by rw [List.length_erase]; split <;> omega)
    obtain ⟨xz,hx⟩ := hw.mem_erase_iff.mp hx
    obtain ⟨yz,hy⟩ := hw.mem_erase_iff.mp hy
    have := pairs x hx y hy xy
    grind
  obtain ⟨haW,hbW,_,_⟩ := (avoid c).resolve_right (by simp)
  obtain ⟨hcW,hdW,cb,db⟩ := (avoid b).resolve_left (by simp)
  have hb' := (List.mem_erase_of_ne ab.symm).mpr hbW
  have hc' := (List.mem_erase_of_ne cb).mpr ((List.mem_erase_of_ne ca).mpr hcW)
  have hd'' := (List.mem_erase_of_ne cd.symm).mpr
    ((List.mem_erase_of_ne db).mpr ((List.mem_erase_of_ne da).mpr hdW))
  refine ⟨W,a,b,c,d,(((W.erase a).erase b).erase c).erase d,hw,hs,hl,?_,hab,hcd,pairs⟩
  exact (List.perm_cons_erase haW).trans (.cons _ ((List.perm_cons_erase hb').trans
    (.cons _ ((List.perm_cons_erase hc').trans (.cons _ (List.perm_cons_erase hd''))))))

/-- Whenever each row misses at least two vertices, the number of missing
pairs strictly exceeds the guaranteed number of missing vertices per row. -/
theorem row_missing_strict {V : List Nat} {es : History} {m : Nat}
    (hd : V.Nodup) (hi : inside V es) (hf : fresh es) (hr : RowBoundOn V m es)
    (hm : m + 2 ≤ V.length) : V.length - m + 1 ≤ unitBound V.length V.length - es.length := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨W,a,b,c,d,U,hw,hs,hl,hperm,_,_,pairs⟩ := two_missing_matching
    (q:=V.length - m - 2) hd hi hf hr (by omega) (by omega)
  have small := matching_bound (hperm.nodup_iff.mp hw)
    (fun x hx y hy => pairs x (hperm.symm.subset hx) y (hperm.symm.subset hy))
    (hperm.symm.subset.trans hs) hr
  have len := hperm.length_eq
  simp only [List.length_cons] at len
  omega

theorem uniform_missing_strict {n m : Nat} {es : History}
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (hm : m + 2 ≤ n) : n - m + 1 ≤ unitBound n n - es.length := by
  simpa only [List.length_range] using row_missing_strict List.nodup_range
    hi hf (rowBoundOn_range.mpr hr) (by simpa using hm)

private theorem gap_two {m : Nat} (hm : 0 < m) :
    unitBound (m+2) m + 3 = unitBound (m+2) (m+2) := by
  have h : unitBound (m+2) m = unitBound m m + (m-1) + (m-1) := by
    unfold unitBound
    rw [List.range_succ,List.range_succ,List.map_append,List.map_append,
      List.sum_append,List.sum_append]
    simp [Nat.min_eq_right (show m-1 ≤ m from by omega),
      Nat.min_eq_right (show m-1 ≤ m+1 from by omega)]
  rw [h,diagonal_bound,diagonal_bound,List.range_succ,List.range_succ,
    List.sum_append,List.sum_append,List.sum_singleton,List.sum_singleton]
  omega

/-- Exact uniform bound when at most two more vertices than row slots occur. -/
theorem uniform_two {n m : Nat} {es : History}
    (hm : 0 < m) (hn : n ≤ m+2) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) : es.length ≤ unitBound n m := by
  by_cases h : n ≤ m+1
  · exact uniform_near hm h hi hf hr
  have he : n = m + 2 := by omega
  subst n
  have eq := gap_two hm
  have missing := uniform_missing_strict hi hf hr (by omega)
  omega

end RA
