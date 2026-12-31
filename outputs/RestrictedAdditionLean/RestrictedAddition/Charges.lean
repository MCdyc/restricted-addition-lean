import RestrictedAddition.Debit
import RestrictedAddition.PadAny

namespace RA.Grouped

/-- Necessary constraints on a *single* integer vector indexed by R.
They depend only on indirect-only paths between the distinguished rows. -/
structure Charges (es : History) (R : List Nat) (s : Nat → Nat) : Prop where
  small : ∀ A B : List Nat, (A++B).Perm R → B.length ≤ 3 →
    unitBound B.length B.length + (B.map (unseen es A)).sum ≤ (B.map s).sum
  total : 3 ≤ R.length → R.length ≤ (R.map s).sum
  equal : 4 < R.length → R.length = (R.map s).sum → ∀ i ∈ R, s i = 1

variable {es tail : History} {L R : List Nat} {t : Nat} {M : Marks} {s : Nat → Nat}

theorem Charges.prefix (nd : R.Nodup) (u : Charges (es++tail) R s)
    (no : ∀ i ∈ R, ∀ j, (i,j) ∉ tail) : Charges es R s := by
  refine ⟨?_,u.total,u.equal⟩
  intro A B p size
  apply Nat.le_trans _ (u.small A B p size)
  apply Nat.add_le_add_left
  have an := (List.nodup_append.mp (p.symm.nodup nd)).1
  have step (i : Nat) : unseen es A i ≤ unseen (es++tail) A i := by
    unfold unseen
    apply List.Nodup.length_le_of_subset (an.filter _)
    intro x hx
    simp only [List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      reaches_spec] at hx ⊢
    exact ⟨hx.1,pathMono (List.sublist_append_left _ _) hx.2.1,
      fun e => (List.mem_append.mp e).elim hx.2.2
        (no x (p.subset (List.mem_append_left B hx.1)) i)⟩
  clear p size
  induction B with
  | nil => simp
  | cons i B ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (step i) ih

theorem debit_budget (w : Setup es L R t) (m : Allocation es L R t M)
    (sm : 3 ≤ t) (small : R.length ≤ t+1) :
    Charges es R (debit es L R M) ∧
      ((R++L).map (deg es)).sum + (R.map (debit es L R M)).sum ≤
        unitBound (R.length+L.length) (t+1) + unitBound R.length R.length := by
  have sum := debit_sum w m (List.Subset.refl R)
  rw [allocation_sum w m] at sum
  have prod (pos : 0 < R.length) : R.length*(R.length-1)+R.length=R.length*R.length := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  refine ⟨⟨fun _ _ => debit_small w m sm,?_,?_⟩,?_⟩
  · intro large
    have := (allocation_triples w m sm large).1
    have := prod (by omega)
    omega
  · intro big same i ir
    have := prod (by omega)
    have eq := ((allocation_triples w m sm (by omega)).2 (by omega)).resolve_right (by omega) i ir
    unfold debit
    omega
  · have endCost := room_finish w small
    have := unitBound_identity (Nat.le_refl R.length)
    rw [List.map_append,List.sum_append]
    omega

end RA.Grouped
