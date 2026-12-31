import RestrictedAddition.GroupPlan
import RestrictedAddition.ComponentBound
import RestrictedAddition.Remaining

namespace RA
open Grouped

variable {n m : Nat} {es : History} {R L : List Nat}

/-- A certificate may put any set of exceptional rows first, in any order.
Its cost minus the usual triangle bounds the excess over the target. -/
theorem uniform_plan {w : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (pl : Plan es L 0 R w) :
    es.length + unitBound R.length R.length ≤ unitBound n m + w := by
  obtain ⟨T,u,ho⟩ := direct_order (W:=L) hi hf (fun x y _ h => hc x y h)
    (List.nodup_append.mp (p.symm.nodup List.nodup_range)).2.1
  have perm := (u.append_left R).trans p
  have st : Setup es T R (m-1) := by
    refine ⟨?_,hf,perm.symm.nodup List.nodup_range,ho,fun x y h => hc x y (u.subset h),?_⟩
    · intro e he
      obtain ⟨x,y,ne⟩ := hi _ he
      exact ⟨perm.symm.subset x,perm.symm.subset y,ne⟩
    · intro i h
      rw [Nat.sub_add_cancel hm]
      exact hr i (List.mem_range.mp (perm.subset h))
  have cnt := plan_bound st (plan_perm u.symm pl)
  have len := perm.length_eq
  rw [List.length_append,List.length_range] at len
  rw [len,Nat.sub_add_cancel hm,(perm.map (deg es)).sum_nat] at cnt
  rw [count_senders (n:=n) (fun e he => List.mem_range.mp (hi e he).2.1)]
  exact cnt

/-- Several groups may lie in one strong component. Earlier groups
need only be protected against later sends into their designated zones. -/
theorem uniform_ordered (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (o : Ordered es L R) : es.length ≤ unitBound n m := by
  have := uniform_plan hm hi hf hr p hc (ordered_plan o)
  omega

/-- Each complete pair saves a unit even if no order restrictions hold. -/
theorem uniform_paired (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) :
    es.length + (exceptions n es).length / 2 ≤ unitBound n m +
      unitBound (exceptions n es).length (exceptions n es).length := by
  obtain ⟨L,p,c⟩ := exceptional_split hi
  obtain ⟨w,pl,eq⟩ := plan_cost es L (exceptions n es)
  have := uniform_plan hm hi hf hr p c pl
  omega

theorem exception_cap (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) :
    es.length + (exceptions n es).length ≤ n*(m-1) := by
  have sum (V : List Nat) (sub : V ⊆ List.range n) :
      (V.map (deg es)).sum + (V.filter (fun y => !(regular n es y))).length ≤
        V.length*(m-1) := by
    induction V with
    | nil => simp
    | cons i V ih =>
      have mem : i ∈ List.range n := sub List.mem_cons_self
      have lt := List.mem_range.mp mem
      have ht := ih (fun {_} h => sub (List.mem_cons_of_mem _ h))
      obtain ⟨a,b⟩ := sender_slots hi hf hr lt
      have reg : deg es i = m-1 → regular n es i = true :=
        fun h => (regular_spec hi lt).mpr (b h)
      change deg es i + 1 ≤ m at a
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      cases h : regular n es i with
      | true => simp [h]; omega
      | false =>
        have ne : deg es i ≠ m-1 := fun e => Bool.false_ne_true (h.symm.trans (reg e))
        simp [h]; omega
  have s := sum (List.range n) (List.Subset.refl _)
  rw [List.length_range] at s
  rw [count_senders (n:=n) (fun e he => List.mem_range.mp (hi e he).2.1)]
  exact s


/-- Four simultaneous bounds, with a subtraction of one per complete pair
and one unit of indegree deficit for every exceptional row. -/
theorem uniform_four_bounds (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) :
    let r := (exceptions n es).length
    es.length ≤ unitBound n m +
      min (unitBound (m-1) (m-1)) (min (unitBound (n-m-1) (n-m-1))
        (min (unitBound r r - r/2) (unitBound m m - r))) := by
  have pair := uniform_paired hm hi hf hr
  have all := uniform_three_bounds hm hi hf hr
  dsimp only
  by_cases cap : m ≤ n
  · have e := exception_cap hi hf hr
    have eq := unitBound_identity cap
    omega
  · have := uniform_two hm (by omega) hi hf hr
    omega

/-- The bound from paired exceptional receivers also applies to the
expanded history in the reduction from sorted positive weights. -/
theorem weighted_paired {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es) :
    let r := (exceptions (n+(m-1)) (expanded n m K a es)).length
    es.length + r / 2 ≤ greedy n K a + unitBound r r := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_paired hpos hi hf (expanded_rows hm hpos hs hl)
  have := expanded_cost hm hpos hs es
  dsimp only
  omega

theorem weighted_components {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es)
    (no : ¬ InternalTriple (n+(m-1)) (expanded n m K a es)) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_components hpos hi hf (expanded_rows hm hpos hs hl) no
  have := expanded_cost hm hpos hs es
  omega

end RA
