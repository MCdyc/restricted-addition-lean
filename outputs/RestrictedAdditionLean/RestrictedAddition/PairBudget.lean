import RestrictedAddition.PairDefs

namespace RA.Pair

private theorem total_paths {es : History} {V S : List Nat} {v : Nat}
    (nd : V.Nodup) (cover : ∀ x, path x v es → x ∈ S) :
    num V (Knows es v) ≤ S.length := by
  classical
  let A := V.filter (fun x => decide (Knows es v x))
  have ha : A.Nodup := nd.filter _
  have sub : A ⊆ S := fun x hx => cover x (of_decide_eq_true (List.mem_filter.mp hx).2)
  exact ha.length_le_of_subset sub

private theorem total_parents {es : History} {V : List Nat}
    (hi : inside V es) (hf : fresh es) (nd : V.Nodup) (v : Nat) :
    (senders v es).length = num V (Parents es v) := by
  classical
  let A := V.filter (fun x => decide (Parents es v x))
  have ha : A.Nodup := nd.filter _
  apply Nat.le_antisymm
  · apply (senders_nodup hf v).length_le_of_subset (l₂ := A)
    intro x hx
    have e := mem_senders.mp hx
    exact List.mem_filter.mpr ⟨(hi _ e).1,decide_eq_true (show Parents es v x from e)⟩
  · apply ha.length_le_of_subset
    intro x hx
    have hp := of_decide_eq_true (List.mem_filter.mp hx).2
    exact mem_senders.mpr hp

private theorem num_head (x : Nat) (L : List Nat) (P : Pred) [Decidable (P x)] :
    num (x::L) P = num L P + if P x then 1 else 0 := by
  classical
  by_cases h : P x <;> simp [num,h]

/-- The two marked rows count their own labels and any known label from
    the other marked row. Only the forward edge contributes to direct inputs. -/
theorem pair_budget_offset {es : History} {L : List Nat} {a b t k : Nat}
    (base : Base es L a b) (rev : (b,a) ∉ es) (hk : k ≤ 1)
    (kp : k = 1 → path b a es) (d : Nat → Nat)
    (cap : ∀ v ∈ a::b::L, ∃ S : List Nat, (∀ x, path x v es → x ∈ S) ∧ S.length + d v ≤ t+1) :
    num L (Knows es a) + k + d a ≤ t ∧ num L (Knows es b) + edge es a b + d b ≤ t ∧
      (senders a es).length + (senders b es).length =
        num L (Parents es a) + num L (Parents es b) + edge es a b := by
  classical
  have self (x : Nat) : (x,x) ∉ es := fun e => (base.hi _ e).2.2 rfl
  obtain ⟨A,hA,hAl⟩ := cap a (by simp)
  obtain ⟨B,hB,hBl⟩ := cap b (by simp)
  have ha := total_paths base.nd hA
  have hb := total_paths base.nd hB
  rw [num_head,num_head] at ha hb
  have ea : (if Knows es a b then 1 else 0) ≥ k := by
    split
    · exact hk
    · next hn =>
      have : k ≠ 1 := fun eq => hn (kp eq)
      omega
  have eb : (if Knows es b a then 1 else 0) ≥ edge es a b := by
    unfold edge
    split
    · split <;> omega
    · next hn =>
      simp [show (a,b) ∉ es from fun e => hn (pathOfEdge e)]
  rw [ite_eq_left (show Knows es a a from pathRefl _ _)] at ha
  rw [ite_eq_left (show Knows es b b from pathRefl _ _)] at hb
  refine ⟨by omega,by omega,?_⟩
  rw [total_parents base.hi base.hf base.nd a,total_parents base.hi base.hf base.nd b,
    num_head,num_head,num_head,num_head]
  by_cases h : (a,b) ∈ es <;> simp [Parents,self,rev,edge,h,Nat.add_assoc]

/-- Without offsets the budget is shared only by the labels in the history. -/
theorem pair_budget {es : History} {L : List Nat} {a b t k : Nat}
    (base : Base es L a b) (rev : (b,a) ∉ es) (hk : k ≤ 1)
    (kp : k = 1 → path b a es)
    (cap : ∀ v ∈ a::b::L, ∃ S : List Nat, (∀ x, path x v es → x ∈ S) ∧ S.length ≤ t+1) :
    num L (Knows es a) + k ≤ t ∧ num L (Knows es b) + edge es a b ≤ t ∧
      (senders a es).length + (senders b es).length =
        num L (Parents es a) + num L (Parents es b) + edge es a b := by
  exact pair_budget_offset base rev hk kp (fun _ => 0) cap

end RA.Pair

