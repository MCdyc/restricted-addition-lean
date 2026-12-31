import RestrictedAddition.ForwardCritical
import RestrictedAddition.FourProfile

namespace RA
open Grouped
variable {n m k : Nat} {es : History} {R : List Nat}

theorem SparseRows.four_limits (z : SparseRows es R k) (four : R.length = 4) :
    indirect es R + 3*k ≤ 3 ∧
      ∀ i ∈ R, unseen es (R.erase i) i + ((R.erase i).map (unseen es [i])).sum + k ≤ 2 := by
  have avg := z.sparse
  obtain ⟨s,c,cost⟩ := z.witness
  rw [four,show unitBound 4 4 = 6 by decide] at avg cost
  refine ⟨by omega,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := c.four_unseen four i hi
  omega

def Enough (g : History) (R : List Nat) : Prop :=
  R.length ≤ 3 ∨
  (R.length - 3) * unitBound R.length R.length <
    (R.length - 3) * indirect g R + (R.length - 1) ∨
  (R.length = 4 ∧ ∃ i ∈ R,
    3 ≤ unseen g (R.erase i) i + ((R.erase i).map (unseen g [i])).sum)

theorem SparseRows.not_enough (z : SparseRows es R k) : ¬Enough es R := by
  rintro (few|dense|⟨four,i,hi,high⟩)
  · have := z.four
    omega
  · have bound := z.sparse
    rw [Nat.mul_succ] at bound
    omega
  · have := (z.four_limits four).2 i hi
    omega

theorem uniform_enough (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (pay : ∀ D B, CriticalBlock n m es D B →
      Enough (Pair.induced es B) (exceptions n (Pair.induced es B))) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,c,s⟩ := sparse_critical (k:=0) hm hi hf hr bad
  exact s.not_enough (pay D B c)

/-- Test the SCCs after removing all transfers whose source eventually
knows the target. Retain the full history inside each selected SCC. -/
theorem forward_sparse (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (bad : unitBound n m + k < es.length) :
    ∃ D B, CriticalBlock n m (forwardOnly es) D B ∧
      4 ≤ m-D.length ∧ m-D.length+3 ≤ B.length ∧
      SparseRows (Pair.induced es B) (exceptions n (Pair.induced es B)) k := by
  obtain ⟨D,B,c,loss⟩ := forward_critical hm hi hf hr bad
  have nd := (List.nodup_append.mp c.nd).2.1
  have sub : B ⊆ List.range n := fun _ hb => c.sub (List.mem_append.mpr (.inr hb))
  have ins : inside B (Pair.induced es B) := by
    intro e he
    obtain ⟨m, q⟩ := List.mem_filter.mp he
    exact ⟨(of_decide_eq_true q).1,(of_decide_eq_true q).2,(hi _ m).2.2⟩
  have fr : fresh (Pair.induced es B) := hf.sublist List.filter_sublist
  have short := c.short
  have pos : 0 < m-D.length := by omega
  obtain ⟨L,p,hc⟩ := split_block hi nd sub
  have sp := sparse_of_overflow nd ins fr pos p hc loss
  have far : m-D.length+3 ≤ B.length := Nat.le_of_not_lt fun le => by
    have := overflow_two nd ins fr pos (by omega)
    omega
  refine ⟨D,B,c,?_,far,sp⟩
  apply Nat.le_of_not_lt
  intro small
  have := unitBound_identity (n:=B.length) (m:=m-D.length) (by omega)
  have := overflow_exception_cap nd sub ins fr pos
  have := sp.four
  have bound := tri_le_tri (a:=m-D.length) (b:=3) (by omega)
  rw [show unitBound 3 3 = 3 by decide] at bound
  omega

def ForwardTest (n m : Nat) (es : History) : Prop :=
  ∀ D B, CriticalBlock n m (forwardOnly es) D B →
    4 ≤ m-D.length → m-D.length+3 ≤ B.length →
      Enough (Pair.induced es B) (exceptions n (Pair.induced es B))

theorem uniform_forward_test (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (test : ForwardTest n m es) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,b,large,far,s⟩ := forward_sparse (k:=0) hm hi hf hr bad
  exact s.not_enough (test D B b large far)

theorem weighted_forward_test {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es)
    (test : ForwardTest (n+(m-1)) m (expanded n m K a es)) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_forward_test hpos hi hf (expanded_rows hm hpos hs hl) test
  have := expanded_cost hm hpos hs es
  omega

theorem input_forward_sparse {K : Nat} {a : State}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ fs m D B, Legal (List.range n) K (sortedValues n a) fs ∧ fs.length = es.length ∧
      Obstruction n m K (sortedValues n a) fs ∧
      let g := expanded n m K (sortedValues n a) fs
      CriticalBlock (n+(m-1)) m (forwardOnly g) D B ∧
      4 ≤ m-D.length ∧ m-D.length+3 ≤ B.length ∧
      SparseRows (Pair.induced g B) (exceptions (n+(m-1)) (Pair.induced g B)) 0 := by
  obtain ⟨fs,m,hf,len,o⟩ := input_counterexample hl bad
  have := o.large_prefix
  obtain ⟨D,B,b,s⟩ := forward_sparse (k:=0) (by omega) o.in_range
    o.unique_pairs o.small_support o.violates_uniform
  exact ⟨fs,m,D,B,hf,len,o,b,s⟩

end RA
