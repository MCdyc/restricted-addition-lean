import RestrictedAddition.Charges

namespace RA.Grouped

variable {es : History} {R : List Nat} {s : Nat → Nat}

/-- The singleton pays for incoming hidden labels. Its complementary
triple pays both for the outgoing labels and for its own three pairs. -/
theorem Charges.four_unseen (c : Charges es R s) (four : R.length = 4) :
    ∀ i ∈ R, unseen es (R.erase i) i ≤ s i ∧
      s i + ((R.erase i).map (unseen es [i])).sum + 3 ≤ (R.map s).sum := by
  intro i hi
  have p : ([i] ++ R.erase i).Perm R := (List.perm_cons_erase hi).symm
  have size : (R.erase i).length = 3 := by rw [List.length_erase_of_mem hi,four]
  have one := c.small (R.erase i) [i] (List.perm_append_comm.trans p) (by simp)
  have three := c.small [i] (R.erase i) p (by omega)
  rw [size,show unitBound 3 3 = 3 from rfl] at three
  constructor
  · simpa only [List.length_singleton,show unitBound 1 1 = 0 from rfl,
      List.map_singleton,List.sum_singleton,Nat.zero_add] using one
  · rw [← (p.map s).sum_nat,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton]
    omega

private theorem sorted_four (s : Nat → Nat) (four : R.length = 4) :
    ∃ a b d e, [a,b,d,e].Perm R ∧ s a ≤ s b ∧ s b ≤ s d ∧ s d ≤ s e := by
  let le := fun x y => decide (s x ≤ s y)
  have p := List.mergeSort_perm R le
  have h := List.pairwise_mergeSort (le:=le)
    (by simp only [le,decide_eq_true_eq]; intros; omega)
    (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; intros; omega) R
  have n := p.length_eq.trans four
  generalize R.mergeSort le = T at p h n
  match T with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at n
  | [a,b,d,e] =>
    simp [le] at h
    exact ⟨a,b,d,e,p,by omega,by omega,by omega⟩

/-- Below six, the two least charges sum to at least one and the three
least sum to at least three. This leaves just three sorted profiles. -/
theorem Charges.four_profile (c : Charges es R s) (_nd : R.Nodup)
    (four : R.length = 4) (bad : (R.map s).sum < 6) :
    ∃ a b d e, [a,b,d,e].Perm R ∧
      ((s a = 0 ∧ s b = 1 ∧ s d = 2 ∧ s e = 2) ∨
       (s a = 1 ∧ s b = 1 ∧ s d = 1 ∧ s e = 1) ∨
       (s a = 1 ∧ s b = 1 ∧ s d = 1 ∧ s e = 2)) := by
  obtain ⟨a,b,d,e,p,ab,bd,de⟩ := sorted_four s four
  have two := c.small [d,e] [a,b] (List.perm_append_comm.trans p) (by simp)
  have three := c.small [e] [a,b,d] (List.perm_append_comm.trans p) (by simp)
  rw [← (p.map s).sum_nat] at bad
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at two three bad
  change 1 + _ ≤ _ at two
  change 3 + _ ≤ _ at three
  exact ⟨a,b,d,e,p,by omega⟩

end RA.Grouped
