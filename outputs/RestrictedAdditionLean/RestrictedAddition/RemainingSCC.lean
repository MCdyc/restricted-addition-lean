import RestrictedAddition.UniformPlan
import RestrictedAddition.GroupExample
import RestrictedAddition.ZoneOrder
import RestrictedAddition.Obstruction

namespace RA
open Grouped

variable {es : History} {n m : Nat} {L R : List Nat}

private theorem reverse_link {a b : Nat} (h : Back (links es L R) a b) :
    Back es b a := by
  induction h with
  | here => exact .here
  | prev e _ ih => exact (interacts_back (links_mem.mp e).2.2).trans ih

theorem component_of_links {a b : Nat} (h : SameComponent (links es L R) a b) :
    SameComponent es a b := ⟨reverse_link h.2,reverse_link h.1⟩

theorem uniform_interactions (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (no : ¬ Tangled es L R) : es.length ≤ unitBound n m := by
  obtain ⟨T,u,o⟩ := zone_order (List.nodup_append.mp (p.symm.nodup List.nodup_range)).1 no
  exact uniform_ordered hm hi hf hr ((u.append_right L).trans p) hc o

/-- An example where the original graph is strongly connected, with
three internal exceptions. The new group certificate applies directly. -/
theorem GroupExample.by_groups : InternalTriple 7 GroupExample.ex ∧
    GroupExample.ex.length ≤ unitBound 7 4 := by
  obtain ⟨i,f,r,tr,R,L,p,c,o⟩ := GroupExample.verified
  exact ⟨tr,uniform_ordered (by decide) i f r p c o⟩

/-- These requirements hold simultaneously in any violation, without
changing the order of its operations. -/
structure HardSCC (n m : Nat) (es : History) : Prop where
  large : 4 ≤ m
  far : m+3 ≤ n
  local_three : InternalTriple n es
  three : 3 ≤ (exceptions n es).length
  few : (exceptions n es).length < unitBound m m
  interacts : ∀ R L, (R++L).Perm (List.range n) → CleanRows es L → Tangled es L R
  unordered : ∀ R L, (R++L).Perm (List.range n) → CleanRows es L → ¬Ordered es L R
  cost : ∀ R L w, (R++L).Perm (List.range n) → CleanRows es L →
    Plan es L 0 R w → unitBound R.length R.length < w

theorem hard_of_violation (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m < es.length) :
    HardSCC n m es := by
  have four : 4 ≤ m := Nat.le_of_not_lt fun h =>
    Nat.not_le_of_lt bad (small_rows_three hm (by omega) hi hf hr)
  have far : m+3 ≤ n := Nat.le_of_not_lt fun h =>
    Nat.not_le_of_lt bad (uniform_two hm (by omega) hi hf hr)
  have tri : InternalTriple n es := Classical.byContradiction
    (fun h => Nat.not_le_of_lt bad (uniform_components hm hi hf hr h))
  refine ⟨four,far,tri,triple_size (internal_triple hi tri),?_,?_,?_,?_⟩
  · have := exception_cap hi hf hr
    have := unitBound_identity (n:=n) (m:=m) (by omega)
    omega
  · intro R L p c
    exact Classical.byContradiction
      (fun h => Nat.not_le_of_lt bad (uniform_interactions hm hi hf hr p c h))
  · intro R L p c o
    exact Nat.not_le_of_lt bad (uniform_ordered hm hi hf hr p c o)
  · intro R L w p c pl
    have := uniform_plan hm hi hf hr p c pl
    omega

/-- Only a prefix with precisely one excess operation needs to be excluded. -/
def RemainingSCC : Prop :=
  ∀ (n m : Nat) (es : History), inside (List.range n) es → fresh es →
    RowBound n m es → es.length = unitBound n m + 1 → HardSCC n m es → False

theorem uniform_iff_remaining_scc : UniformSet ↔ RemainingSCC := by
  constructor
  · intro u n m es hi hf hr len h
    have := h.large
    have := u n m es (by omega) hi hf hr
    omega
  · intro rem
    apply uniform_iff_remaining.mpr
    intro n m es four _ hi hf hr len _ _
    exact rem n m es hi hf hr len (hard_of_violation (by omega) hi hf hr (by omega))

theorem input_scc_obstruction {K : Nat} {a : State}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ fs m, Legal (List.range n) K (sortedValues n a) fs ∧ fs.length = es.length ∧
      Obstruction n m K (sortedValues n a) fs ∧
      HardSCC (n+(m-1)) m (expanded n m K (sortedValues n a) fs) := by
  obtain ⟨fs,m,hf,len,o⟩ := input_counterexample hl bad
  have := o.large_prefix
  exact ⟨fs,m,hf,len,o,hard_of_violation (by omega) o.in_range o.unique_pairs
    o.small_support o.violates_uniform⟩

end RA
