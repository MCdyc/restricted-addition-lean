import RestrictedAddition.PairDefs
import RestrictedAddition.OrderSubset

namespace RA.Pair

/-- Mark the first qualifying vertices whose internal predecessors, even
    together with all external predecessors of X, number less than q. -/
theorem mark_loose {es : History} {L : List Nat} {a b : Nat} (base : Loose es L a b)
    (X : Pred) (q : Nat) :
    ∃ B : List Nat, B.Nodup ∧ B ⊆ L ∧
      B.length = min (num L X) (q - num L (Ext L es X)) ∧
      ∀ i ∈ B, X i ∧ ((senders i es).filter fun j => decide (j ∈ L)).length < q := by
  classical
  let A := L.filter (fun i => decide (X i))
  let E := L.filter (fun i => decide (Ext L es X i))
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).2
  have hs : A.Sublist L := List.filter_sublist
  have ha : ∀ i ∈ A, X i := fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨B,hb,sub,hlen,first⟩ :=
    first_few (d := min A.length (q - E.length)) (P := X) nd
      ⟨A,nd.sublist hs,hs.subset,Nat.min_le_left _ _,ha⟩
  refine ⟨B,hb,sub,hlen.symm,?_⟩
  intro i hi
  obtain ⟨hxi,earlier⟩ := first i hi
  refine ⟨hxi,?_⟩
  have inc : (senders i es).filter (fun j => decide (j ∈ L)) ⊆ B.erase i ++ E := by
    intro j hj
    obtain ⟨hji,hjL⟩ := List.mem_filter.mp hj
    have hj' := of_decide_eq_true hjL
    have edge := mem_senders.mp hji
    apply List.mem_append.mpr
    by_cases hx : X j
    · have lt := order_lt nd base.ho hj' (sub hi) (base.hi _ edge) edge
      obtain ⟨hjne,ne⟩ := earlier j hj' hx lt
      exact .inl ((List.mem_erase_of_ne ne).mpr hjne)
    · exact .inr (List.mem_filter.mpr ⟨hj',decide_eq_true ⟨hx,i,sub hi,hxi,edge⟩⟩)
  have hn : ((senders i es).filter (fun j => decide (j ∈ L))).Nodup :=
    (senders_nodup base.hf i).filter _
  have bound := hn.length_le_of_subset inc
  rw [List.length_append,List.length_erase_of_mem hi] at bound
  have := List.length_pos_of_mem hi
  omega

theorem mark {es : History} {L : List Nat} {a b : Nat} (base : Base es L a b)
    (X : Pred) (q : Nat) :
    ∃ B : List Nat, B.Nodup ∧ B ⊆ L ∧
      B.length = min (num L X) (q - num L (Ext L es X)) ∧
      ∀ i ∈ B, X i ∧ ((senders i es).filter fun j => decide (j ∈ L)).length < q :=
  mark_loose base.loose X q

end RA.Pair
