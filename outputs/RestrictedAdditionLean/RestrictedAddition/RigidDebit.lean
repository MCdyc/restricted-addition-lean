import RestrictedAddition.DebitGeneral
import RestrictedAddition.AllocationSwap

namespace RA.Grouped

variable {es : History} {L R B F : List Nat} {t i x : Nat} {M : Marks}

/-- An excess of two on four designated rows forces equality
    in every column of every allocation. -/
theorem four_flat (w : Setup es L R t) (four : R.length = 4) (sm : 3 ≤ t)
    (bad : (L.map (room es R t)).sum + 7 < (R.map (deg es)).sum)
    (m : Allocation es L R t M) (hx : x ∈ R) :
    deg es x = takeCount L M x + 2 := by
  let s := debit es L R M
  have c : Charges es R s := (debit_budget w m sm (by omega)).1
  have total := c.total (by omega)
  have sum := debit_sum w m (List.Subset.refl _)
  rw [allocation_sum w m,four] at sum
  change (R.map s).sum + _ = _ at sum
  have lower (y : Nat) (hy : y ∈ R) : s y ≤ 1 := by
    have p : ([y] ++ R.erase y).Perm R := (List.perm_cons_erase hy).symm
    have len : (R.erase y).length = 3 := by rw [List.length_erase_of_mem hy,four]
    have h := c.small _ _ p (by omega)
    rw [len, show unitBound 3 3 = 3 by decide] at h
    have eq := (p.map s).sum_nat
    rw [List.singleton_append,List.map_cons,List.sum_cons] at eq
    omega
  have aux : ∀ D : List Nat, D ⊆ R → (D.map s).sum ≤ D.length := by
    intro D
    induction D with
    | nil => simp
    | cons y D ih =>
      intro h
      obtain ⟨hy,sub⟩ := List.cons_subset.mp h
      have := lower y hy
      have := ih sub
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have rest := aux (R.erase x) List.erase_subset
  rw [List.length_erase_of_mem hx] at rest
  rw [((List.perm_cons_erase hx).map s).sum_nat,List.map_cons,List.sum_cons] at total
  have one : s x = 1 := by have := lower x hx; omega
  unfold s debit at one
  omega

private theorem rigid_hit (w : Setup es L R t) (four : R.length = 4) (sm : 3 ≤ t)
    (bad : (L.map (room es R t)).sum + 7 < (R.map (deg es)).sum)
    (m : Allocation es L R t M) (il : i ∈ L) (pos : 0 < room es R t i)
    (hx : x ∈ R) (miss : (x,i) ∉ es) : x ∈ M i := by
  apply Classical.byContradiction
  intro free
  have len : 0 < (M i).length := by rw [m.size i il]; exact pos
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp len)
  obtain ⟨N,n,_,more,_⟩ := exchange w m il hx miss free hy
  have := four_flat w four sm bad m hx
  have := four_flat w four sm bad n hx
  omega

private theorem room_cover (w : Setup es L R t) (four : R.length = 4) (sm : 3 ≤ t)
    (bad : (L.map (room es R t)).sum + 7 < (R.map (deg es)).sum)
    (m : Allocation es L R t M) (sub : B ⊆ R) (bn : B.Nodup) :
    (L.map (room es B t)).sum ≤ (B.map (takeCount L M)).sum := by
  let f (i : Nat) := (B.filter fun x => decide (x ∈ M i)).length
  have sumB (D : List Nat) : (B.map (takeCount D M)).sum = (D.map f).sum := by
    induction D with
    | nil =>
      rw [show takeCount [] M = fun _ => 0 from rfl]
      simp [List.map_const',List.sum_replicate_nat]
    | cons i D ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      unfold f
      clear ih sub bn
      induction B with
      | nil => simp
      | cons x B ih =>
        by_cases hx : x ∈ M i <;> simp [takeCount,hx] at ih ⊢ <;> omega
  have row (i : Nat) (il : i ∈ L) : room es B t i ≤ f i := by
    let p := fun x => decide ((x,i) ∈ es)
    have split (D : List Nat) : sends es D i + (D.filter (fun x => !p x)).length = D.length := by
      simpa only [sends,p,List.length_append] using (List.filter_append_perm p D).length_eq
    by_cases pos : 0 < room es B t i
    · have br := split B
      have er := split R
      have sup : B.filter (fun x => !p x) ⊆ R.filter (fun x => !p x) := by
        intro x h
        exact List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
      have pr : 0 < room es R t i := by
        have np : 0 < (B.filter (fun x => !p x)).length := by unfold room at pos; omega
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp np)
        have := List.length_pos_of_mem (sup hx)
        unfold room at pos ⊢
        omega
      have sb : B.filter (fun x => !p x) ⊆ B.filter (fun x => decide (x ∈ M i)) := by
        intro x h
        obtain ⟨xb,ne⟩ := List.mem_filter.mp h
        exact List.mem_filter.mpr ⟨xb,decide_eq_true
          (rigid_hit w four sm bad m il pr (sub xb) (by simpa [p] using ne))⟩
      have count : (B.filter (fun x => !p x)).length ≤ f i := List.Nodup.length_le_of_subset (bn.filter _) sb
      unfold room
      omega
    · omega
  rw [sumB]
  suffices ∀ D : List Nat, D ⊆ L → (D.map (room es B t)).sum ≤ (D.map f).sum from
    this L (List.Subset.refl _)
  intro D
  induction D with
  | nil => simp
  | cons i D ih =>
    intro h
    obtain ⟨il,sub⟩ := List.cons_subset.mp h
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (row i il) (ih sub)


/-- For each choice of one or two rows, some node in these rows
    or their ordinary cones must receive two distinct external sends. -/
theorem four_contact (w : Setup es L R t) (four : R.length = 4) (sm : 3 ≤ t)
    (bad : (L.map (room es R t)).sum + 7 < (R.map (deg es)).sum)
    (p : (B++F).Perm R) (size : B.length = 1 ∨ B.length = 2) :
    ∃ i, (i ∈ B ∨ i ∈ L ∧ zone es L B i) ∧ 2 ≤ sends es F i := by
  obtain ⟨M,m⟩ := allocate w
  have bn := (List.nodup_append.mp (p.symm.nodup (List.nodup_append.mp w.nd).1)).1
  have sub : B ⊆ R := fun _ h => p.subset (List.mem_append_left _ h)
  have paid := room_cover w four sm bad m sub bn
  have val : B.map (deg es) = B.map (fun i => takeCount L M i + 2) :=
    List.map_congr_left (fun _ h => four_flat w four sm bad m (sub h))
  have zero : ([]++B++F).Perm R := p
  have credit' := room_step w zero
  rw [List.nil_append] at credit'
  apply Classical.byContradiction
  intro none
  have fit : Fits es L B F ([] : List Nat).length 1 := by
    constructor
    · intro i hi
      have : ¬2 ≤ sends es F i := fun h => none ⟨i,.inl hi,h⟩
      simp only [List.length_nil]
      omega
    · intro i hi hz
      have : ¬2 ≤ sends es F i := fun h => none ⟨i,.inr ⟨hi,hz⟩,h⟩
      simp only [List.length_nil]
      omega
  have cost := group_bound w zero size fit
  rw [val,sum_plus (f:=takeCount L M) (g:=fun _ => 2),List.map_const',
    List.sum_replicate_nat] at cost
  rcases size with len | len
  · rw [len,show unitBound 1 1 = 0 by decide] at cost
    omega
  · rw [len,show unitBound 2 2 = 1 by decide] at cost
    omega

/-- A necessary local obstruction to the sharpened global error bound. -/
structure RigidFour (es : History) (L R : List Nat) (t : Nat) : Prop where
  setup : Setup es L R t
  four : R.length = 4
  size : 3 ≤ t
  clear : Gate.Clear es R
  sparse : (Pair.induced es R).length ≤ 3
  flat : ∀ {M}, Allocation es L R t M → ∀ x ∈ R, deg es x = takeCount L M x + 2
  rigid : ∀ i ∈ L, ¬ Flexible es R t i
  contact : ∀ B F, (B++F).Perm R → B.length = 1 ∨ B.length = 2 →
    ∃ i, (i ∈ B ∨ i ∈ L ∧ zone es L B i) ∧ 2 ≤ sends es F i

theorem rigid_four (w : Setup es L R t) (four : R.length = 4) (sm : 3 ≤ t)
    (bad : (L.map (room es R t)).sum + 7 < (R.map (deg es)).sum) :
    RigidFour es L R t := by
  obtain ⟨M,m⟩ := allocate w
  have lo : ∀ i ∈ R, debit es L R M i ≤ 1 := by
    intro i ir
    have := four_flat w four sm bad m ir
    unfold debit
    omega
  obtain ⟨clear,sparse⟩ := low_four_sparse w m sm (by omega)
    (List.nodup_append.mp w.nd).1 (List.Subset.refl _) four lo
  refine ⟨w,four,sm,clear,sparse,fun n _ hx => four_flat w four sm bad n hx,?_,
    fun _ _ p size => four_contact w four sm bad p size⟩
  intro i il flex
  obtain ⟨x,hx,miss,free⟩ := available w m il flex
  exact free (rigid_hit w four sm bad m il flex.1 hx miss)

theorem allowance_of_no_rigid
    (exclude : ∀ {g T C u}, RigidFour g T C u → False) : FourAllowance 0 := by
  intro g T C u w _ four sm _
  exact Nat.le_of_not_lt (fun h => exclude (rigid_four w four sm h))


/-- Removing a designated row which did not send to y leaves y
    saturated. Even a single newly vacant place would improve
    the projection inequality on the other three rows. -/
theorem RigidFour.saturated (q : RigidFour es L R t) (hx : x ∈ R)
    {y : Nat} (hy : y ∈ R) (xy : x ≠ y) (miss : (x,y) ∉ es)
    {S : List Nat} (cover : ∀ z, path z y (Pair.induced es (R.erase x ++ L)) → z ∈ S) :
    t+1 ≤ S.length := by
  have w := q.setup
  obtain ⟨M,m⟩ := allocate w
  let B := R.erase x
  have p : ([x]++B).Perm R := (List.perm_cons_erase hx).symm
  have yb : y ∈ B := (List.mem_erase_of_ne xy.symm).mpr hy
  have len : B.length = 3 := by unfold B; rw [List.length_erase_of_mem hx,q.four]
  have sub : B ⊆ R := List.erase_subset
  have degEq : B.map (deg es) = B.map (fun i => takeCount L M i + 2) :=
    List.map_congr_left (fun _ h => q.flat m _ (sub h))
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := full_project w p
  have yd : d y = 0 := by
    have h := eq y yb
    have same : senders y es ⊆ senders y (Pair.induced es (B++L)) := by
      intro z hz
      have zy := mem_senders.mp hz
      have zne : z ≠ x := fun e => miss (e ▸ zy)
      have zv : z ∈ B++L := by
        rcases List.mem_append.mp (w.hi _ zy).1 with zr | zl
        · exact List.mem_append_left L ((List.mem_erase_of_ne zne).mpr zr)
        · exact List.mem_append_right B zl
      exact mem_senders.mpr (List.mem_filter.mpr ⟨zy,decide_eq_true
        ⟨zv,List.mem_append_left _ yb⟩⟩)
    have le : deg es y ≤ deg (Pair.induced es (B++L)) y :=
      (senders_nodup w.hf y).length_le_of_subset same
    have nop : ¬ path x y es := fun hp => miss (q.clear _ hx _ hy xy hp)
    have no : unseen es [x] y = 0 := by simp [unseen,reaches_spec,nop]
    omega
  apply Nat.le_of_not_lt
  intro spare
  let add (i : Nat) := if i = y then 1 else 0
  let d' (i : Nat) := d i + add i
  have limit (i : Nat) (ib : i ∈ B) : d' i ≤ [x].length := by
    by_cases e : i = y
    · subst i; simp [d',yd,add]
    · simpa [d',add,e] using ds i ib
  have cap' (i : Nat) (il : i ∈ B++L) :
      ∃ T : List Nat, (∀ z, path z i (Pair.induced es (B++L)) → z ∈ T) ∧
        T.length + d' i ≤ t+1 := by
    by_cases e : i = y
    · subst i
      exact ⟨S,cover,by simp [d',yd,add]; omega⟩
    · simpa only [d',add,ite_eq_right e,Nat.add_zero] using cap i il
  have fix (i : Nat) (ib : i ∈ B) : deg es i + unseen es [x] i + add i =
      deg (Pair.induced es (B++L)) i + d' i := by
    rw [eq i ib,Nat.add_assoc]
  have h := subscore w m p (k:=3) (fun _ _ u => triple_score u len q.size)
    (f:=fun i => deg es i + unseen es [x] i + add i) limit fix cap' ord hc hi
  rw [sum_plus,sum_plus,degEq,sum_plus (f:=takeCount L M) (g:=fun _ => 2),
    List.map_const',List.sum_replicate_nat,len,List.length_singleton] at h
  have pos : 0 < (B.map add).sum := by
    rw [((List.perm_cons_erase yb).map add).sum_nat]
    simp [add]; omega
  omega

end RA.Grouped



