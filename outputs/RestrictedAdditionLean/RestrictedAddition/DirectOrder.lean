import RestrictedAddition.Direct

namespace RA

/-- Repeatedly take a source. The direct-path hypothesis persists on any
    subset of vertices, without changing the original history. -/
theorem direct_order {V W : List Nat} {es : History}
    (hi : inside V es) (hf : fresh es) (hd : DirectOn es (fun i => i ∈ W))
    (hw : W.Nodup) :
    ∃ L : List Nat, L.Perm W ∧ L.Pairwise (fun x y => (y,x) ∉ es) := by
  by_cases h : W = []
  · subst W
    exact ⟨[],List.Perm.refl _,List.Pairwise.nil⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨y,hy,hsrc⟩ := source_of_direct hi hf hd ⟨a,ha⟩
  have hlt : (W.erase y).length < W.length := by
    rw [List.length_erase_of_mem hy]
    have := List.length_pos_of_mem hy
    omega
  have hd' : DirectOn es (fun i => i ∈ W.erase y) := fun x z hx hz =>
    hd x z (List.mem_of_mem_erase hx) (List.mem_of_mem_erase hz)
  obtain ⟨L,hp,ho⟩ := direct_order hi hf hd' (hw.erase y)
  refine ⟨y :: L, (hp.cons y).trans (List.perm_cons_erase hy).symm,
    List.pairwise_cons.mpr ⟨?_,ho⟩⟩
  exact fun x hx => hsrc x (List.mem_of_mem_erase (hp.mem_iff.mp hx))
termination_by W.length
decreasing_by exact hlt

/-- Each used edge within the list goes from a smaller to a larger index. -/
theorem order_lt {L : List Nat} {es : History} {x y : Nat}
    (hd : L.Nodup) (ho : L.Pairwise (fun x y => (y,x) ∉ es))
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (h : (x,y) ∈ es) :
    L.idxOf x < L.idxOf y := by
  induction L with
  | nil => contradiction
  | cons z L ih =>
    obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨hp,ho'⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [List.idxOf_cons,hne]
    have hzx : z ≠ x := fun e => hn (e ▸ hx')
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hp _ hx' h).elim
    have hzy : z ≠ y := fun e => hn (e ▸ hy')
    simpa [List.idxOf_cons,hzx,hzy] using ih hd' ho' hx' hy'

/-- Distinct direct senders within the list lie in the prefix before y. -/
theorem order_predecessors {L : List Nat} {es : History} {y : Nat}
    (hd : L.Nodup) (ho : L.Pairwise (fun x y => (y,x) ∉ es))
    (hf : fresh es) (hy : y ∈ L) (ne : (y,y) ∉ es) :
    ((senders y es).filter (fun x => decide (x ∈ L))).length ≤ L.idxOf y := by
  have hs : (senders y es).filter (fun x => decide (x ∈ L)) ⊆ L.take (L.idxOf y) := by
    intro x hx
    obtain ⟨hs,hm⟩ := List.mem_filter.mp hx
    have he := mem_senders.mp hs
    have hx' := of_decide_eq_true hm
    have hne : x ≠ y := fun eq => ne (eq ▸ he)
    have lt := order_lt hd ho hx' hy hne he
    have bound := List.idxOf_lt_length_of_mem hx'
    exact List.mem_take_iff_getElem.mpr
      ⟨L.idxOf x, by omega, List.getElem_idxOf bound⟩
  have hn : ((senders y es).filter (fun x => decide (x ∈ L))).Nodup :=
    (senders_nodup hf y).filter _
  exact Nat.le_trans (hn.length_le_of_subset hs)
    (List.length_take_le _ _)

end RA

