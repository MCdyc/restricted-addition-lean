import RestrictedAddition.RowDefs

namespace RA.Rows

private def loss (es : History) (i : Nat) := 2 - (senders i es).length

private theorem received_at_most_two {n i : Nat} {es : History}
    (hg : Good n es) (hi : i < n) : (senders i es).length ≤ 2 := by
  obtain ⟨S,hc,hs⟩ := hg.2.2 i hi
  have hd : (i :: senders i es).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,senders_nodup hg.2.1 i⟩
    intro h
    exact (hg.1 (i,i) (mem_senders.mp h)).2.2 rfl
  have hsub : i :: senders i es ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · exact hc _ (pathRefl _ _)
    · exact hc _ (pathOfEdge (mem_senders.mp he))
  have h := hd.length_le_of_subset hsub
  rw [List.length_cons] at h
  omega

private theorem total_loss {n : Nat} {es : History} (hg : Good n es) :
    es.length + ((List.range n).map (loss es)).sum = 2*n := by
  rw [count_senders (n := n) (fun e he => List.mem_range.mp (hg.1 e he).2.1)]
  suffices ∀ V : List Nat, (∀ i ∈ V, i < n) →
      (V.map (fun i => (senders i es).length)).sum + (V.map (loss es)).sum = 2*V.length by
    simpa using this (List.range n) (fun _ h => List.mem_range.mp h)
  intro V
  induction V with
  | nil => simp
  | cons i V ih =>
    intro h
    have hs := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have hv : (senders i es).length + loss es i = 2 := by
      have := received_at_most_two hg (h i List.mem_cons_self)
      unfold loss
      omega
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

private theorem loss_empty {n i : Nat} {es : History} (he : EmptyRow n es i) :
    loss es i = 2 := by
  have hh : senders i es = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun x hx => he.2 x (mem_senders.mp hx)
  simp [loss,hh]

private theorem loss_single {n i x : Nat} {es : History}
    (hg : Good n es) (hs : Single n es i x) : 1 ≤ loss es i := by
  have hsub : senders i es ⊆ [x] := by
    intro y hy
    exact List.mem_singleton.mpr (hs.2.2 y (mem_senders.mp hy))
  have h := (senders_nodup hg.2.1 i).length_le_of_subset hsub
  simp only [List.length_cons,List.length_nil] at h
  unfold loss
  omega

private theorem pull {V : List Nat} {i : Nat} (es : History) (hi : i ∈ V) :
    (V.map (loss es)).sum = loss es i + ((V.erase i).map (loss es)).sum := by
  simpa using ((List.perm_cons_erase hi).map (loss es)).sum_nat

private theorem three_lost {n : Nat} {es : History} (hg : Good n es) (h : Deficit n es) :
    3 ≤ ((List.range n).map (loss es)).sum := by
  rcases h with ⟨u,v,hu,hv,hn⟩ | ⟨v,w,x,hv,hw⟩ | ⟨u,v,w,x,y,z,hu,hv,hw,h₁,h₂,h₃⟩
  · have hu' := List.mem_range.mpr hu.1
    have hv' := (List.mem_erase_of_ne hn.symm).mpr (List.mem_range.mpr hv.1)
    rw [pull es hu', pull es hv', loss_empty hu,loss_empty hv]
    omega
  · have hn : w ≠ v := fun h => hv.2 x (h ▸ hw.2.1)
    have hv' := List.mem_range.mpr hv.1
    have hw' := (List.mem_erase_of_ne hn).mpr (List.mem_range.mpr hw.1)
    rw [pull es hv', pull es hw', loss_empty hv]
    have := loss_single hg hw
    omega
  · have hu' := List.mem_range.mpr hu.1
    have hv' := (List.mem_erase_of_ne h₁.symm).mpr (List.mem_range.mpr hv.1)
    have hw' := (List.mem_erase_of_ne h₃.symm).mpr
      ((List.mem_erase_of_ne h₂.symm).mpr (List.mem_range.mpr hw.1))
    rw [pull es hu',pull es hv',pull es hw']
    have := loss_single hg hu
    have := loss_single hg hv
    have := loss_single hg hw
    omega

private theorem bound_formula {n : Nat} (hn : 2 ≤ n) :
    unitBound n 3 + 3 = 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have step : unitBound (n+1) 3 = unitBound n 3 + 2 := by
        unfold unitBound
        rw [List.range_succ,List.map_append,List.sum_append]
        simp [Nat.min_eq_right h]
      rw [step]
      specialize ih h
      omega
    · have heq : n = 1 := by omega
      subst n
      decide

/-- Under a three-label cover, the deficit witnesses account for three
unused incoming slots, hence at most two transfers per row minus three. -/
theorem deficit_bound {n : Nat} {es : History} (hn : 2 ≤ n) (hg : Good n es)
    (h : Deficit n es) : es.length ≤ unitBound n 3 := by
  have := total_loss hg
  have := three_lost hg h
  have := bound_formula hn
  omega

end RA.Rows
