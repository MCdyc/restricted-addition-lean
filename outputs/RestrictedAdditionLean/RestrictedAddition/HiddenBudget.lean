import RestrictedAddition.FourHidden

namespace RA.FourHidden
open Grouped Pair Realize

variable {V L R T : List Nat} {es : History} {h k t : Nat}

def vacancies (V : List Nat) (es : History) (R : List Nat) (h : Nat) :=
  (R.map fun y => if width V es y < h then R.length - width R es y else 0).sum

private theorem unseen_single (es : History) (R : List Nat) (i : Nat) :
    unseen es R i = (R.map (fun x => unseen es [x] i)).sum := by
  induction R with
  | nil => simp [unseen]
  | cons x R ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [unseen,List.filter_cons,List.filter_nil]
    split <;> simp [Nat.add_comm]


private theorem units (V : List Nat) (es : History) (h y : Nat) (T : List Nat) :
    ((T.map fun x => min (h - width V es y) ([x].length - width [x] es y)).sum) =
      if width V es y < h then T.length - width T es y else 0 := by
  induction T with
  | nil => simp [width]
  | cons x T ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have u := width_le T es y
    by_cases reach : reaches x y es = true
    · by_cases low : width V es y < h <;> simp only [low,↓reduceIte] <;>
        simp [width,reach] at * <;> omega
    · by_cases low : width V es y < h <;> simp only [low,↓reduceIte] <;>
        simp [width,reach] at * <;> omega

theorem load_eq (V : List Nat) (es : History) (R : List Nat) (h : Nat) :
    load V es R h = indirect es R + vacancies V es R h := by
  unfold load indirect vacancies
  rw [← sum_plus]
  congr 1
  apply List.map_congr_left
  intro y hy
  unfold gain
  rw [sum_plus,units,← unseen_single]
  have wy : width R es y = width (R.erase y) es y + 1 := by
    have eq := ((List.perm_cons_erase hy).filter (fun i => reaches i y es)).length_eq
    simpa only [List.filter_cons,(reaches_spec y y es).mpr (pathRefl y es),
      ↓reduceIte,List.length_cons,width] using eq
  rw [wy,List.length_erase_of_mem hy,Nat.sub_sub]
  simp only [Nat.add_comm 1]

theorem four_budget (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) :
    totalFlex es L R (h-1) + indirect es R + vacancies V es R h ≤ 3 := by
  have pos := b.2.2.2.2
  let k := es.length - (unitBound V.length h + rowOverflow V es h)
  have q := (actual b p hc (by rw [four]; exact SmallerLocal.four)
    (k:=k) (by unfold k; omega)).1
  rw [load_eq,four,show unitBound 4 4 = 6 by decide] at q
  unfold k at q
  omega

theorem all_labels (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) (saturated : 3 ≤ totalFlex es L R (h-1) + indirect es R)
    {y : Nat} (hy : y ∈ R) (low : width V es y < h) :
    ∀ x ∈ R, path x y es := by
  have q := four_budget b p hc four
  unfold vacancies at q
  rw [((List.perm_cons_erase hy).map _).sum_nat,List.map_cons,List.sum_cons,
    ite_eq_left low] at q
  intro x hx
  apply Classical.byContradiction
  intro no
  have eq := ((List.perm_cons_erase hx).filter (fun i => reaches i y es)).length_eq
  have no' := mt (reaches_spec x y es).mp no
  rw [List.filter_cons,ite_eq_right no'] at eq
  have le : width R es y ≤ (R.erase x).length := Nat.le_trans (Nat.le_of_eq eq) (List.length_filter_le _ _)
  rw [List.length_erase_of_mem hx] at le
  omega

private theorem split_total {L : List Nat} {r t : Nat} (hd : L.Nodup) :
    unitBound (r+L.length) (t+1) =
      unitBound r (t+1) + (L.map (fun i => min (L.idxOf i + r) t)).sum := by
  have idx : L.map (fun i => L.idxOf i) = List.range L.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,hd.idxOf_getElem]
  unfold unitBound
  rw [List.range_add,List.map_append,List.sum_append,Nat.add_sub_cancel,
    ← idx,List.map_map,List.map_map]
  simp only [Function.comp_def,Nat.add_comm r]


def gaps (es : History) (L R : List Nat) (t : Nat) :=
  (L.map fun i => min (L.idxOf i + R.length) t - min (ordinary es L i + R.length) t).sum

/-- Ordinary rows spend an extra unit of local discrepancy for each
missing predecessor below their cut-off. The overflow terms are retained. -/
theorem cost_identity (b : Loss V es h) (p : (R++L).Perm V)
    (w : Setup es L R t) (sm : R.length ≤ h)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    (R.map (deg es)).sum = (L.map (room es R (h-1))).sum +
      (R.map fun i => width V es i - h).sum + unitBound R.length R.length + k +
      gaps es L R (h-1) := by
  have hd := (List.nodup_append.mp w.nd).2.1
  have pos := b.2.2.2.1
  have card := p.length_eq
  rw [List.length_append] at card
  have split := split_total (r:=R.length) (t:=h-1) hd
  have diag : unitBound R.length h = unitBound R.length R.length := by
    unfold unitBound
    congr 1
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  rw [Nat.sub_add_cancel pos,diag,card] at split
  have eq : (L.map (deg es)).sum + (L.map (room es R (h-1))).sum +
      gaps es L R (h-1) = (L.map (fun i => min (L.idxOf i + R.length) (h-1))).sum +
      (L.map fun i => width V es i - h).sum := by
    unfold gaps
    rw [← sum_plus,← sum_plus,← sum_plus]
    congr 1
    apply List.map_congr_left
    intro i il
    have iv := p.subset (List.mem_append_right R il)
    have ub : width V es i ≤ deg es i + 1 := by
      apply (width_spec b.1 b.2.1 iv).mpr
      refine ⟨i::senders i es,?_,Nat.le_refl _⟩
      intro x hp
      by_cases ne : x = i
      · exact List.mem_cons.mpr (.inl ne)
      · exact List.mem_cons.mpr (.inr (mem_senders.mpr (w.hc x i il ne hp)))
    have lower := (degree_width b.1 b.2.1 b.2.2.1 iv).1
    have ord : ordinary es L i ≤ L.idxOf i :=
      order_predecessors hd w.ho w.hf il (fun h => (w.hi _ h).2.2 rfl)
    have parts := degree_parts w i
    have : sends es R i ≤ R.length := List.length_filter_le _ _
    unfold room
    omega
  have len := degree_sum_on w.nd w.hi
  rw [List.map_append,List.sum_append] at len
  unfold rowOverflow at diff
  rw [← (p.map _).sum_nat,List.map_append,List.sum_append] at diff
  omega


/-- For an arbitrary order of the ordinary rows compatible with the
edges, the sharpened estimate also charges every missing predecessor. -/
theorem pressure (b : Loss V es h) (p : (R++L).Perm V)
    (w : Setup es L R t) (sm : R.length ≤ h) (prev : SmallerLocal R.length)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    (R.length-1)*(k + gaps es L R (h-1)) + totalFlex es L R (h-1) +
      indirect es R + vacancies V es R h ≤ unitBound R.length R.length := by
  obtain ⟨d,_,degBound,upper,_⟩ := estimate b p w.hc prev diff
  have eq := cost_identity b p w sm diff
  have kd : k + gaps es L R (h-1) ≤ d := by omega
  rw [load_eq] at upper
  have := Nat.mul_le_mul_left (R.length-1) kd
  omega

theorem min_threshold (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) : 4 ≤ h := by
  have bad := b.2.2.2.2
  have pos := b.2.2.2.1
  have card := p.length_eq
  rw [List.length_append] at card
  have sub := Quad.labels V
  have cap := overflow_exception_cap b.1 sub b.2.1 b.2.2.1 pos
  have num := (Quad.actual b.1 sub b.2.1 b.2.2.1 pos p hc (by omega) bad).length_eq
  apply Nat.le_of_not_lt
  intro lt
  have eq := unitBound_identity (n:=V.length) (m:=h) (by omega)
  have le : unitBound h h ≤ 3 := by
    rcases show h = 1 ∨ h = 2 ∨ h = 3 from by omega with rfl|rfl|rfl <;> decide
  omega

/-- With four exceptional rows and at least one internal hidden pair,
the count of ordinary predecessors must reach the cutoff at each row. -/
theorem no_gaps (b : Loss V es h) (p : (R++L).Perm V)
    (w : Setup es L R t) (four : R.length = 4) (hidden : 0 < indirect es R) :
    gaps es L R (h-1) = 0 ∧
    (R.map (deg es)).sum = (L.map (room es R (h-1))).sum +
      (R.map fun i => width V es i - h).sum + 7 := by
  have sm : R.length ≤ h := by rw [four]; exact min_threshold b p w.hc four
  have eq := (actual_four b p w.hc four hidden).1.symm
  have bound := pressure b p w sm (by rw [four]; exact SmallerLocal.four) eq
  have c := cost_identity b p w sm eq
  rw [four,show unitBound 4 4 = 6 by decide] at bound c
  omega

theorem all_earlier (b : Loss V es h) (p : (R++L).Perm V)
    (hc : CleanRows es L) (ord : L.Pairwise (fun x y => (y,x) ∉ es))
    (four : R.length = 4) (hidden : 0 < indirect es R) {i : Nat} (il : i ∈ L)
    (sparse : ordinary es L i + 4 < h-1) :
    ∀ j ∈ L, L.idxOf j < L.idxOf i → (j,i) ∈ es := by
  have nd := p.symm.nodup b.1
  have hi : inside (R++L) es := fun e he =>
    ⟨p.symm.subset (b.2.1 e he).1,p.symm.subset (b.2.1 e he).2.1,(b.2.1 e he).2.2⟩
  have w : Setup es L R V.length := ⟨hi,b.2.2.1,nd,ord,hc,fun y hy =>
    ⟨V,fun x hp => source_mem b.2.1 (p.subset hy) hp,Nat.le_succ _⟩⟩
  have g := (no_gaps b p w four hidden).1
  unfold gaps at g
  rw [((List.perm_cons_erase il).map _).sum_nat,List.map_cons,List.sum_cons] at g
  have low : L.idxOf i ≤ ordinary es L i := by omega
  intro j jl lt
  apply Classical.byContradiction
  intro miss
  let A := (senders i es).filter (fun x => decide (x ∈ L))
  have jn : j ∉ A := fun a => miss (mem_senders.mp (List.mem_filter.mp a).1)
  have dn : (j::A).Nodup := List.nodup_cons.mpr ⟨jn,(senders_nodup w.hf i).filter _⟩
  have sub : j::A ⊆ L.take (L.idxOf i) := by
    intro x hx
    have mem : x ∈ L ∧ L.idxOf x < L.idxOf i := by
      rcases List.mem_cons.mp hx with rfl|a
      · exact ⟨jl,lt⟩
      obtain ⟨send,ok⟩ := List.mem_filter.mp a
      have xl := of_decide_eq_true ok
      have e := mem_senders.mp send
      have ne : x ≠ i := (hi _ e).2.2
      refine ⟨xl,?_⟩
      have xlim := List.idxOf_lt_length_of_mem xl
      have ilim := List.idxOf_lt_length_of_mem il
      have neq : L.idxOf x ≠ L.idxOf i := by
        intro same
        have val := List.getElem_idxOf xlim
        simp only [same] at val
        exact ne (val.symm.trans (List.getElem_idxOf ilim))
      apply Nat.lt_of_not_ge
      intro ge
      have rev := List.pairwise_iff_getElem.mp ord (i:=L.idxOf i) (j:=L.idxOf x)
        ilim xlim (by omega)
      rw [List.getElem_idxOf ilim,List.getElem_idxOf xlim] at rev
      exact rev e
    have xl := List.idxOf_lt_length_of_mem mem.1
    exact List.mem_take_iff_getElem.mpr ⟨L.idxOf x,by have := mem.2; omega,
      List.getElem_idxOf xl⟩
  have le := dn.length_le_of_subset sub
  rw [List.length_take,List.length_cons] at le
  change A.length ≥ _ at low
  omega


/-- Original histories need not be bounded and no order on L is assumed.
Choose an ordinary topological order, on which all four budgets hold. -/
theorem ordered (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    ∃ T, T.Perm L ∧ T.Pairwise (fun x y => (y,x) ∉ es) ∧
      3*(k + gaps es T R (h-1)) + totalFlex es L R (h-1) + indirect es R +
        vacancies V es R h ≤ 6 := by
  obtain ⟨T,w,perm,_,_⟩ := local_setup (Nat.zero_lt_succ V.length) b.2.1 b.2.2.1
    (fun i iv => ⟨V,fun _ hp => source_mem b.2.1 iv hp,Nat.le_succ _⟩) b.1 p hc
  have sm : R.length ≤ h := by rw [four]; exact min_threshold b p hc four
  have q := pressure b ((perm.append_left R).trans p) w sm
    (by rw [four]; exact SmallerLocal.four) diff
  rw [four,show unitBound 4 4 = 6 by decide] at q
  unfold totalFlex at q ⊢
  rw [(perm.map _).sum_nat] at q
  exact ⟨T,perm,w.ho,q⟩

/-- If three hidden incidences are already present then no ordinary
row below the threshold can have more than h-5 ordinary predecessors. -/
theorem low_ordinary (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) (hidden : 3 ≤ indirect es R)
    {i : Nat} (il : i ∈ L) (low : width V es i < h) :
    ordinary es L i + 4 ≤ h-1 := by
  have iv := p.subset (List.mem_append_right R il)
  have degree := (degree_width b.1 b.2.1 b.2.2.1 iv).1
  have budget := four_budget b p hc four
  unfold totalFlex at budget
  rw [((List.perm_cons_erase il).map _).sum_nat,List.map_cons,List.sum_cons] at budget
  obtain ⟨T,w,perm,_,_⟩ := local_setup (Nat.zero_lt_succ V.length) b.2.1 b.2.2.1
    (fun i iv => ⟨V,fun _ hp => source_mem b.2.1 iv hp,Nat.le_succ _⟩) b.1 p hc
  have eq := degree_parts w i
  have same : ordinary es T i = ordinary es L i := by
    unfold ordinary
    congr 1
    apply List.filter_congr
    intro x _
    simp only [perm.mem_iff]
  rw [same] at eq
  unfold room at budget
  split at budget <;> omega

theorem four_threshold (b : Loss V es 4) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) (hidden : 3 ≤ indirect es R) :
    ∀ i ∈ V, 4 ≤ width V es i := by
  intro i iv
  apply Nat.le_of_not_lt
  intro low
  rcases List.mem_append.mp (p.symm.subset iv) with ir|il
  · have cover := all_labels b p hc four (by omega) ir low
    have rb : R ⊆ V.filter (fun x => reaches x i es) := by
      intro x hx
      exact List.mem_filter.mpr ⟨p.subset (List.mem_append_left L hx),
        (reaches_spec _ _ _).mpr (cover x hx)⟩
    have rn := (List.nodup_append.mp (p.symm.nodup b.1)).1
    have le : R.length ≤ width V es i := rn.length_le_of_subset rb
    omega
  · have := low_ordinary b p hc four hidden il low
    omega

end RA.FourHidden
