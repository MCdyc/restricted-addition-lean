import RestrictedAddition.LateCut
import RestrictedAddition.OrderSubset
import RestrictedAddition.LossOrder
import RestrictedAddition.SlotCount

namespace RA

/-- The nonexceptional vertices have a topological order. -/
theorem except_order {n v : Nat} {es : History}
    (hi : inside (List.range n) es) (hf : fresh es)
    (hc : ExceptOne es v) (hv : v < n) :
    ∃ L : List Nat, (v::L).Perm (List.range n) ∧
      L.Pairwise (fun x y => (y,x) ∉ es) ∧ IncreasesOff es v L.idxOf := by
  have hm := List.mem_range.mpr hv
  have hd : DirectOn es (fun i => i ∈ (List.range n).erase v) :=
    fun x y _ hy => hc x y (List.nodup_range.mem_erase_iff.mp hy).1
  obtain ⟨L,perm,ord⟩ :=
    direct_order hi hf hd (List.nodup_range.erase v)
  refine ⟨L,(perm.cons v).trans (List.perm_cons_erase hm).symm,ord,?_⟩
  intro x y nx ny e
  obtain ⟨hx,hy,nxy⟩ := hi _ e
  exact order_lt (perm.symm.nodup (List.nodup_range.erase v)) ord
    (perm.mem_iff.mpr ((List.mem_erase_of_ne nx).mpr hx))
    (perm.mem_iff.mpr ((List.mem_erase_of_ne ny).mpr hy)) nxy e

theorem except_slots {n v : Nat} {L : List Nat} {es : History} (hi : inside (List.range n) es)
    (hf : fresh es) (hp : (v::L).Perm (List.range n))
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) {i : Nat} (h : i ∈ L) :
    (senders i es).length ≤ L.idxOf i + 1 ∧
    ((v,i) ∉ es → (senders i es).length ≤ L.idxOf i) := by
  have nd := (List.nodup_cons.mp (hp.symm.nodup List.nodup_range)).2
  have pre := order_predecessors nd ho hf h (fun e => (hi _ e).2.2 rfl)
  let A := (senders i es).filter (fun x => decide (x ∈ L))
  have sub : senders i es ⊆ v :: A := by
    intro x hx
    rcases List.mem_cons.mp (hp.mem_iff.mpr (hi _ (mem_senders.mp hx)).1) with e | k
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hx,decide_eq_true k⟩))
  have le := (senders_nodup hf i).length_le_of_subset sub
  change A.length ≤ L.idxOf i at pre
  rw [List.length_cons] at le
  refine ⟨by omega,?_⟩
  intro hv
  have sub' : senders i es ⊆ A := by
    intro x hx
    rcases List.mem_cons.mp (sub hx) with rfl | h'
    · exact (hv (mem_senders.mp hx)).elim
    · exact h'
  exact Nat.le_trans ((senders_nodup hf i).length_le_of_subset sub') pre

/-- The desired sharp bound, allowing cycles. All labels reaching a row
other than v must be self or a direct input. The exceptional row may have
any number of indirect labels. -/
theorem uniform_one_row {n v m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (hv : v < n) (hc : ExceptOne es v) :
    es.length ≤ unitBound n m := by
  obtain ⟨L,hp,ho,rank⟩ := except_order hi hf hc hv
  obtain ⟨out,nd⟩ := List.nodup_cons.mp (hp.symm.nodup List.nodup_range)
  have lt (i : Nat) (h : i ∈ L) : i < n :=
    List.mem_range.mp (hp.mem_iff.mp (List.mem_cons_of_mem v h))
  have inL (x y : Nat) (e : (x,y) ∈ es) (h : x ≠ v) : x ∈ L :=
    (List.mem_cons.mp (hp.mem_iff.mpr (hi _ e).1)).resolve_left h
  have sub : senders v es ⊆ L :=
    fun {x} h => inL x v (mem_senders.mp h) (hi _ (mem_senders.mp h)).2.2
  have bound (i : Nat) (h : i ∈ L) :
      (senders i es).length ≤ min (L.idxOf i + 1) (m-1) := by
    have := (except_slots hi hf hp ho h).1
    have := (sender_slots hi hf hr (lt i h)).1
    omega
  obtain ⟨S,cover,size⟩ := hr v hv
  have inc : v :: senders v es ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cover x (pathRefl x es)
    · exact cover x (pathOfEdge (mem_senders.mp hx))
  obtain ⟨B,bd,bs,be,bp⟩ :=
    first_few (P:=BeforeSet es v) (d:=(senders v es).length) nd
      ⟨senders v es,senders_nodup hf _,sub,Nat.le_refl _,
        fun _ h => sender_before (mem_senders.mp h)⟩
  have better (i : Nat) (h : i ∈ B) :
      (senders i es).length < m-1 ∧ (senders i es).length ≤ L.idxOf i := by
    obtain ⟨insideB,first⟩ := bp i h
    have cut {z : Nat} := before_cut (z:=z) hi hf hc rank insideB
    have nin : (v,i) ∉ es := fun e =>
      (cut e (fun hv' => before_ne hi hf hc rank hv' rfl)).1 rfl
    refine ⟨?_,(except_slots hi hf hp ho (bs h)).2 nin⟩
    apply slot_count size (senders_nodup hf v) (fun hx => out (sub hx))
      inc bd h be (senders_nodup hf i)
    intro z hz
    have e := mem_senders.mp hz
    by_cases hz' : BeforeSet es v z
    · have nz := before_ne hi hf hc rank hz'
      exact .inl (first z (inL z i e nz) hz'
        (rank _ _ nz (before_ne hi hf hc rank insideB) e))
    · obtain ⟨ne,p,missing⟩ := cut e hz'
      exact .inr ⟨cover _ p,ne,missing⟩
  have lower := ordered_loss (f:=fun i => (senders i es).length)
    (d:=(senders v es).length) nd bound ⟨B,bd,bs,Nat.le_of_eq be,better⟩
  have he : L.length + 1 = n := hp.length_eq.trans List.length_range
  rw [he,Nat.sub_add_cancel hm] at lower
  rw [count_senders (n:=n) (fun e h => List.mem_range.mp (hi _ h).2.1),
    ← (hp.map (fun i => (senders i es).length)).sum_nat, List.map_cons, List.sum_cons,
    Nat.add_comm]
  exact lower

end RA
