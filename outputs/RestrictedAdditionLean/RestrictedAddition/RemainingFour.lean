import RestrictedAddition.EarlyFinish

namespace RA
open Gate Grouped

variable {n m : Nat} {es : History}

/-- Exactly three distinguished rows. Any or all of their pairs may
be missing and their labels may propagate indirectly. -/
theorem uniform_three {R L : List Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) : es.length ≤ unitBound n m := by
  by_cases sm : m ≤ 3
  · exact small_rows_three hm sm hi hf hr
  obtain ⟨T,w,_,_,sz⟩ := setup_for hm hi hf hr p hc
  have k := three_bound es T R (m-1) w (by omega) three
  rw [Nat.sub_add_cancel hm,← three,← sz] at k
  exact k

/-- The exception test is local to the induced history of each relevant
whole strongly connected component. There is no global bound on the
number of exceptional rows. -/
theorem uniform_three_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (few : ∀ D B, CriticalBlock n m es D B →
      (exceptions n (Pair.induced es B)).length ≤ 3) :
    es.length ≤ unitBound n m :=
  uniform_three_of_early Early.early_missing hm hi hf hr few

theorem uniform_three_exceptions (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (few : (exceptions n es).length ≤ 3) : es.length ≤ unitBound n m := by
  apply uniform_three_components hm hi hf hr
  intro D B _
  have nd : (exceptions n (Pair.induced es B)).Nodup := List.nodup_range.filter _
  exact Nat.le_trans (nd.length_le_of_subset (fun _ h => (internal_exceptions hi h).2)) few

/-- A formulation with a condition on every maximal SCC. -/
def ThreePerComponent (n : Nat) (es : History) : Prop :=
  ∀ B : List Nat, B.Nodup → B ⊆ List.range n → B ≠ [] →
    (∀ x ∈ B, ∀ y ∈ B, SameComponent es x y) →
    (∀ x ∈ B, ∀ y, SameComponent es x y → y ∈ B) →
    (exceptions n (Pair.induced es B)).length ≤ 3

theorem uniform_three_per_component (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (few : ThreePerComponent n es) :
    es.length ≤ unitBound n m := by
  apply uniform_three_components hm hi hf hr
  intro D B b
  exact few B (List.nodup_append.mp b.nd).2.1
    (fun _ hb => b.sub (List.mem_append.mpr (.inr hb))) b.ne b.same b.maximal

theorem weighted_three_components {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es)
    (few : ∀ D B, CriticalBlock (n+(m-1)) m (expanded n m K a es) D B →
      (exceptions (n+(m-1)) (Pair.induced (expanded n m K a es) B)).length ≤ 3) :
    es.length ≤ greedy n K a :=
  weighted_three_of_orders Early.early_missing Five.other_orders hm hpos hs hl few

/-- A violation would occur in one *whole* SCC with at least four
internal exceptions. Its row widths are charged at an optimized threshold. -/
theorem four_core_of_violation (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m < es.length) :
    ∃ D B h, CriticalBlock n m es D B ∧
      StrongCore n B (Pair.induced es B) h ∧
      4 ≤ (exceptions n (Pair.induced es B)).length ∧
      unitBound B.length h + rowOverflow B (Pair.induced es B) h <
        (Pair.induced es B).length := by
  obtain ⟨D,B,h,b,loss,c,wrong⟩ := strong_core_at hm hi hf hr bad
  refine ⟨D,B,h,b,c,?_,wrong⟩
  apply Nat.le_of_not_lt
  intro sm
  have big : 3 < m := Nat.lt_of_not_ge fun k =>
    Nat.not_le_of_lt bad (small_rows_three hm k hi hf hr)
  have three := Nat.le_antisymm (Nat.le_of_lt_succ sm) c.many
  obtain ⟨L,p,hc⟩ := split_block hi c.nd c.sub
  obtain ⟨fs,fi,ff,fr,pm,fc,_,cost⟩ := attach_block hi hf hr b p hc
  obtain ⟨T,w,_,_,sz⟩ := local_setup hm fi ff fr b.nd pm fc
  have bound := three_bound fs T _ _ w (by omega) three
  rw [degree_sum_on b.nd fi] at cost
  rw [Nat.sub_add_cancel hm,← three,← sz] at bound
  exact Nat.not_le_of_lt loss (Nat.le_trans cost bound)

/-- The remaining open inequality. Four is a lower bound. -/
def RemainingFour : Prop :=
  ∀ n B g h, StrongCore n B g h → 4 ≤ (exceptions n g).length →
    g.length ≤ unitBound B.length h + rowOverflow B g h

theorem uniform_iff_remaining_four : UniformSet ↔ RemainingFour := by
  constructor
  · intro u n B g h c _
    exact overflow_of_uniform u c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large)
  · intro rem n m g hm hi hf hr
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨_,B,h,_,c,q,wrong⟩ := four_core_of_violation hm hi hf hr bad
    exact Nat.not_le_of_lt wrong (rem n B _ h c q)

theorem positive_of_remaining_four (r : RemainingFour) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_remaining_four.mpr r)

/-- A better legal plan in the original order would yield a violation
of the single-component inequality in the expanded history. -/
theorem input_four_core {K : Nat} {a : State}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ fs m D B h, Legal (List.range n) K (sortedValues n a) fs ∧ fs.length = es.length ∧
      Obstruction n m K (sortedValues n a) fs ∧
      let g := expanded n m K (sortedValues n a) fs
      CriticalBlock (n+(m-1)) m g D B ∧
      StrongCore (n+(m-1)) B (Pair.induced g B) h ∧
      4 ≤ (exceptions (n+(m-1)) (Pair.induced g B)).length ∧
      unitBound B.length h + rowOverflow B (Pair.induced g B) h <
        (Pair.induced g B).length := by
  obtain ⟨fs,m,hf,len,o⟩ := input_counterexample hl bad
  have := o.large_prefix
  obtain ⟨D,B,h,b,c,q,wrong⟩ := four_core_of_violation (by omega) o.in_range
    o.unique_pairs o.small_support o.violates_uniform
  exact ⟨fs,m,D,B,h,hf,len,o,b,c,q,wrong⟩

end RA
