import RestrictedAddition.MultiCut
import RestrictedAddition.MultiCount
import RestrictedAddition.UniformGap

namespace RA

/-- Charge a regular row once for each exceptional row that selected it.
Even when several exceptional rows select the same row, the charges fit. -/
private theorem charge_regular {R L : List Nat} {es : History} {n m : Nat}
    (hi : inside (R ++ L) es) (hf : fresh es) (hd : (R ++ L).Nodup)
    (hp : (R ++ L).Perm (List.range n)) (hr : RowBound n m es)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) (B : Nat → List Nat)
    (hb : ∀ v ∈ R, RowWitness R L es v (B v)) {i : Nat} (h : i ∈ L) :
    (senders i es).length + (R.filter (fun v => decide (i ∈ B v))).length ≤
      min (L.idxOf i + R.length) (m-1) := by
  let K := R.filter fun v => decide (i ∈ B v)
  have kr : K ⊆ R := List.filter_sublist.subset
  have kd : K.Nodup := (List.nodup_append.mp hd).1.filter _
  have exclude (v : Nat) (hk : v ∈ K) : v ∉ senders i es :=
    fun he => (hb v (kr hk)).misses i (of_decide_eq_true (List.mem_filter.mp hk).2)
      (mem_senders.mp he)
  have pos := extra_slots hi hf hd ho h kd kr exclude
  refine Nat.le_min.mpr ⟨pos,?_⟩
  by_cases empty : K = []
  · have hn : inside (List.range n) es := by
      intro e he
      obtain ⟨a,b,c⟩ := hi e he
      exact ⟨hp.mem_iff.mp a,hp.mem_iff.mp b,c⟩
    have ilt := List.mem_range.mp (hp.mem_iff.mp (List.mem_append.mpr (.inr h)))
    have cap := (sender_slots hn hf hr ilt).1
    change (senders i es).length + K.length ≤ m-1
    rw [empty,List.length_nil]
    omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ empty
  have data := hb v (kr hv)
  have ii : i ∈ B v := of_decide_eq_true (List.mem_filter.mp hv).2
  have vl := List.mem_range.mp (hp.mem_iff.mp (List.mem_append.mpr (.inl (kr hv))))
  obtain ⟨S,cover,size⟩ := hr v vl
  have inc : v :: senders v es ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cover x (pathRefl x es)
    · exact cover x (pathOfEdge (mem_senders.mp hx))
  have ne : v ∉ senders v es := fun e => (hi _ (mem_senders.mp e)).2.2 rfl
  apply multi_slot (L:=L) size (senders_nodup hf v) ne inc data.nd ii data.size
    (senders_nodup hf i) kd kr (List.nodup_append.mp hd).1 exclude
  · intro j hj
    exact (List.mem_append.mp (hi _ (mem_senders.mp hj)).1).symm
  · intro j hj jl
    exact (data.boundary i ii j hj jl).imp_right (fun h' => ⟨cover _ h'.1,h'.2⟩)

def allowance (R : List Nat) (es : History) : Nat :=
  (R.map (fun v => min (R.length-1) (senders v es).length)).sum

/-- Multiple exceptional receivers. After paying for all the regular rows,
the remaining term is the sum of truncated indegrees on R. -/
theorem uniform_multi_sharp {R W : List Nat} {es : History} {n m : Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (hp : (R ++ W).Perm (List.range n))
    (hc : CleanRows es W) (small : R.length ≤ m) :
    es.length + unitBound R.length R.length ≤ unitBound n m + allowance R es := by
  have dw := (List.nodup_append.mp (hp.symm.nodup List.nodup_range)).2.1
  obtain ⟨L,pl,ho⟩ := direct_order hi hf
    (W:=W) (fun x y _ hy => hc x y hy) dw
  have p : (R ++ L).Perm (List.range n) := (pl.append_left R).trans hp
  have hd := p.symm.nodup List.nodup_range
  have il : inside (R ++ L) es := by
    intro e he
    obtain ⟨a,b,c⟩ := hi e he
    exact ⟨p.mem_iff.mpr a,p.mem_iff.mpr b,c⟩
  have cl : CleanRows es L := fun x y hy => hc x y (pl.mem_iff.mp hy)
  have pick (v : Nat) : ∃ B, v ∈ R → RowWitness R L es v B := by
    by_cases h : v ∈ R
    · obtain ⟨B,b⟩ := row_witness il hf hd ho cl h
      exact ⟨B,fun _ => b⟩
    · exact ⟨[],fun k => (h k).elim⟩
  obtain ⟨B,hb⟩ := Classical.skolem.mp pick
  have budgets (v : Nat) (hv : v ∈ R) :
      (senders v es).length ≤ R.length-1 + (L.filter (fun i => decide (i ∈ B v))).length := by
    have w := hb v hv
    have sub : B v ⊆ L.filter (fun i => decide (i ∈ B v)) :=
      fun {_} h => List.mem_filter.mpr ⟨w.sub h,decide_eq_true h⟩
    have := w.nd.length_le_of_subset sub
    have := w.size
    omega
  have count := multi_count_sharp (t:=m-1) (f:=fun i => (senders i es).length)
    (by omega) (fun v i => decide (i ∈ B v))
    (fun _ h => charge_regular il hf hd p hr ho B hb h)
    budgets (List.nodup_append.mp hd).2.1
  have eq := p.length_eq
  rw [List.length_append,List.length_range] at eq
  rw [eq,Nat.sub_add_cancel hm, (p.map (fun i => (senders i es).length)).sum_nat] at count
  rw [count_senders (n:=n) (fun e h => List.mem_range.mp (hi _ h).2.1)]
  exact count

private theorem cap_allowance (R : List Nat) (es : History) :
    allowance R es ≤ R.length * (R.length - 1) := by
  suffices ∀ (r : Nat) (A : List Nat),
      (A.map (fun v => min r (senders v es).length)).sum ≤ A.length * r from
    this (R.length - 1) R
  intro r A
  induction A with
  | nil => simp
  | cons x A ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- If only r rows can have indirect labels, the excess over the conjectured
bound is at most r choose 2. There is no restriction on n, m or the cycles. -/
theorem uniform_multi {R W : List Nat} {es : History} {n m : Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (hp : (R ++ W).Perm (List.range n))
    (hc : CleanRows es W) :
    es.length ≤ unitBound n m + unitBound R.length R.length := by
  by_cases small : R.length ≤ m
  · have hs := uniform_multi_sharp hm hi hf hr hp hc small
    have cap := cap_allowance R es
    have eq := unitBound_identity (Nat.le_refl R.length)
    omega
  · have b := uniform_gap hm hi hf hr
    have mono : ∀ k l : Nat, k ≤ l → unitBound k k ≤ unitBound l l := by
      intro k l h
      rw [diagonal_bound,diagonal_bound]
      induction h with
      | refl => exact Nat.le_refl _
      | step _ ih =>
        rw [List.range_succ,List.sum_append]
        exact Nat.le_trans ih (Nat.le_add_right _ _)
    exact Nat.le_trans b (Nat.add_le_add_left (mono _ _ (by omega)) _)

end RA
