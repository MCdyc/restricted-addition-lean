import RestrictedAddition.MultiCut
import RestrictedAddition.BlockCount
import RestrictedAddition.UniformClique

namespace RA

/-- A partition into ordered blocks. Edges between blocks point forward.
Within each block, v is the sole receiver exempted from the direct-input
condition. Labels from earlier blocks need not be direct. -/
inductive Blocks (es : History) : List Nat → Prop where
  | empty : Blocks es []
  | extend {R W : List Nat} {v : Nat} (old : Blocks es R)
      (order : ∀ x ∈ v::W, ∀ y ∈ R, (x,y) ∉ es)
      (localRows : ∀ x y, x ∈ v::W → y ∈ W → x ≠ y → path x y es → (x,y) ∈ es) :
      Blocks es (R ++ (v::W))

private def restrictTo (es : History) (V : List Nat) : History :=
  es.filter (fun e => decide (e.2 ∈ V))

private theorem restrict_senders {es : History} {V : List Nat} {i : Nat} (h : i ∈ V) :
    senders i (restrictTo es V) = senders i es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases q : b = i
    · subst b
      simp [restrictTo,senders,h] at ih ⊢
      exact ih
    · by_cases z : b ∈ V <;> simp [restrictTo,senders,z,q] at ih ⊢ <;> exact ih

private theorem row_cap_on {V : List Nat} {es : History} {m i : Nat}
    (hi : inside V es) (hf : fresh es) (hr : RowBoundOn V m es) (h : i ∈ V) :
    (senders i es).length ≤ m-1 := by
  obtain ⟨S,hc,hs⟩ := hr i h
  have hd : (i :: senders i es).Nodup :=
    List.nodup_cons.mpr ⟨fun hx => (hi _ (mem_senders.mp hx)).2.2 rfl,senders_nodup hf i⟩
  have sub : i :: senders i es ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact hc x (pathRefl _ _)
    · exact hc x (pathOfEdge (mem_senders.mp h'))
  have := hd.length_le_of_subset sub
  rw [List.length_cons] at this
  omega

private theorem append_block {es : History} {R L : List Nat} {v m : Nat}
    (hm : 0 < m) (hi : inside ((v::R) ++ L) es) (hf : fresh es)
    (hd : ((v::R) ++ L).Nodup) (hr : RowBoundOn ((v::R) ++ L) m es)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es))
    (hc : ∀ x y, x ∈ v::L → y ∈ L → x ≠ y → path x y es → (x,y) ∈ es)
    (prev : (R.map (fun i => (senders i es).length)).sum ≤ unitBound R.length m) :
    ((R ++ (v::L)).map (fun i => (senders i es).length)).sum ≤
        unitBound (R ++ (v::L)).length m := by
  have vm : v ∈ v::R := List.mem_cons_self
  obtain ⟨B,w⟩ := local_row_witness hi hf hd ho hc vm
  obtain ⟨dr,dl,_⟩ := List.nodup_append.mp hd
  have vh := List.mem_append.mpr (Or.inl vm : v ∈ v::R ∨ v ∈ L)
  have vc := row_cap_on hi hf hr vh
  have eq : (senders v es).length - R.length = B.length := by simpa using w.size
  have mt : m-1+1 = m := Nat.sub_add_cancel hm
  rw [← mt] at prev ⊢
  apply block_count dl w.nd w.sub vc eq _ prev
  intro i h
  by_cases b : i ∈ B
  · rw [ite_eq_left b]
    have no : ∀ z ∈ [v], z ∉ senders i es := by
      intro z hz he
      have : z = v := by simpa using hz
      subst z
      exact w.misses i b (mem_senders.mp he)
    have k : [v] ⊆ v :: R := (List.singleton_sublist.mpr vm).subset
    have kd : [v].Nodup := by simp
    have ok := extra_slots hi hf hd ho h kd k no
    refine Nat.le_min.mpr ⟨by simpa using ok, ?_⟩
    obtain ⟨S,cover,size⟩ := hr v vh
    have inc : v :: senders v es ⊆ S := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact cover x (pathRefl x es)
      · exact cover x (pathOfEdge (mem_senders.mp hx))
    have ne : v ∉ senders v es := fun e => (hi _ (mem_senders.mp e)).2.2 rfl
    apply multi_slot (L:=L) size (senders_nodup hf v) ne inc w.nd b w.size
      (senders_nodup hf i) kd k dr no
    · intro j hj
      exact (List.mem_append.mp (hi _ (mem_senders.mp hj)).1).symm
    · intro j hj jl
      exact (w.boundary i b j hj jl).imp_right (fun h' => ⟨cover _ h'.1,h'.2⟩)
  · rw [ite_eq_right b,Nat.add_zero]
    have ok := extra_slots hi hf hd ho h (List.nodup_nil) (List.nil_subset _) (by simp)
    exact Nat.le_min.mpr ⟨by simpa using ok, row_cap_on hi hf hr (List.mem_append.mpr (.inr h))⟩

/-- Induct on the block order. We only use the receiver restriction when
calling append_block, so no operation has to be moved to a new time. -/
theorem blocks_bound {n m : Nat} {V : List Nat} {es : History}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (blocks : Blocks es V) (hd : V.Nodup)
    (sub : V ⊆ List.range n)
    (closed : ∀ x y, (x,y) ∈ es → y ∈ V → x ∈ V) :
    (V.map (fun i => (senders i es).length)).sum ≤ unitBound V.length m := by
  induction blocks with
  | empty => simp
  | @extend R W v _ order localRows ih =>
    obtain ⟨dr,dw,_⟩ := List.nodup_append.mp hd
    have lift (x : Nat) (h : x ∈ R) := List.mem_append.mpr (Or.inl h : x ∈ R ∨ x ∈ v::W)
    have prev := ih dr (fun {x} hx => sub (lift x hx)) (fun x y e hy =>
      (List.mem_append.mp (closed x y e (lift _ hy))).resolve_right (fun xh => order x xh y hy e))
    obtain ⟨L,pl,ho⟩ := direct_order (W:=W) hi hf
      (fun x y hx hy => localRows x y (List.mem_cons_of_mem _ hx) hy)
      (List.nodup_cons.mp dw).2
    have pm : (R ++ v::L).Perm (R ++ v::W) := (pl.cons v).append_left R
    have pp : ((v::R) ++ L).Perm (R ++ v::W) := List.perm_middle.symm.trans pm
    let V := R ++ (v::W)
    let f := restrictTo es V
    have sl : f.Sublist es := List.filter_sublist
    have rf (x y : Nat) (h : y ∈ V) (e : (x,y) ∈ es) : (x,y) ∈ f :=
      List.mem_filter.mpr ⟨e,decide_eq_true h⟩
    have insideF : inside ((v::R) ++ L) f := by
      rintro ⟨x,y⟩ e
      have ym : y ∈ V := of_decide_eq_true (List.mem_filter.mp e).2
      have old := sl.subset e
      exact ⟨pp.mem_iff.mpr (closed x y old ym),pp.mem_iff.mpr ym,(hi _ old).2.2⟩
    have rows : RowBoundOn ((v::R) ++ L) m f := by
      intro i h
      obtain ⟨S,c,l⟩ := hr i (List.mem_range.mp (sub (pp.mem_iff.mp h)))
      exact ⟨S, fun x p => c x (pathMono sl p),l⟩
    have map_eq {Z : List Nat} (h : Z ⊆ V) :
        Z.map (fun i => (senders i f).length) = Z.map (fun i => (senders i es).length) :=
      List.map_congr_left fun _ he => congrArg List.length (restrict_senders (h he))
    have prevF : (R.map (fun i => (senders i f).length)).sum ≤ unitBound R.length m := by
      rw [map_eq (fun {i} h => lift i h)]
      exact prev
    have loc : ∀ x y, x ∈ v::L → y ∈ L → x ≠ y → path x y f → (x,y) ∈ f := by
      intro x y hx hy ne p
      exact rf x y (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (pl.mem_iff.mp hy))))
        (localRows x y ((pl.cons v).mem_iff.mp hx) (pl.mem_iff.mp hy) ne (pathMono sl p))
    have h := append_block hm insideF (List.Pairwise.sublist sl hf)
      (pp.symm.nodup hd) rows (ho.imp (fun h e => h (sl.subset e))) loc prevF
    rw [map_eq pm.subset, (pm.map _).sum_nat, pm.length_eq] at h
    exact h

theorem uniform_blocks {n m : Nat} {V : List Nat} {es : History}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (hp : V.Perm (List.range n)) (h : Blocks es V) :
    es.length ≤ unitBound n m := by
  have b := blocks_bound hm hi hf hr h (hp.symm.nodup List.nodup_range) hp.subset
    (fun x y e _ => hp.mem_iff.mpr (hi _ e).1)
  rw [(hp.map _).sum_nat,hp.length_eq,List.length_range] at b
  rw [count_senders (n:=n) (fun e he => List.mem_range.mp (hi e he).2.1)]
  exact b

end RA
