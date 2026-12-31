import RestrictedAddition.ActualProjection

namespace RA.FourHidden
open Grouped Pair Realize

variable {V L R A B : List Nat} {es : History} {h k t δ : Nat}

/-- If a distinguished row is below the threshold, deleting A releases even
the places of labels in A which never reached it, up to the spare capacity.
This is additional to paying for the hidden labels from A. -/
def gain (V : List Nat) (es : History) (h : Nat) (A : List Nat) (y : Nat) : Nat :=
  unseen es A y + min (h - width V es y) (A.length - width A es y)

/-- When deleting one distinguished row, every missing transfer into
an underfull row costs a unit, even if its label never arrived. -/
def load (V : List Nat) (es : History) (R : List Nat) (h : Nat) :=
  (R.map fun y => ((R.erase y).map fun x => gain V es h [x] y).sum).sum

private theorem project_gain (w : Setup es L R t) (p : (A++B).Perm R) :
    ∃ d : Nat → Nat, (∀ y ∈ B, d y ≤ A.length) ∧
      (∀ y ∈ B, deg es y + gain (R++L) es (t+1) A y =
        deg (Pair.induced es (B++L)) y + d y) ∧
      (∀ i ∈ B++L, ∃ S : List Nat, (∀ z, path z i (Pair.induced es (B++L)) → z ∈ S) ∧
        S.length + d i ≤ t+1) ∧
      (∀ i ∈ L, ordinary (Pair.induced es (B++L)) L i = ordinary es L i) ∧
      CleanRows (Pair.induced es (B++L)) L ∧
      inside (B++L) (Pair.induced es (B++L)) := by
  have fit : Fits es L B [] A.length A.length := by simp [Fits,sends]
  obtain ⟨_,_,_,_,ord,clean,ins⟩ :=
    project w (by simpa using p : (A++B++[]).Perm R) fit
  let V := B++L
  let C (i : Nat) := A.filter (fun z => reaches z i es)
  have perm : (A++V).Perm (R++L) := by simpa [V] using p.append_right L
  obtain ⟨na,nv,dis⟩ := List.nodup_append.mp (perm.symm.nodup w.nd)
  have sl : (Pair.induced es V).Sublist es := List.filter_sublist
  have hf : fresh (Pair.induced es V) := List.Pairwise.sublist sl w.hf
  have mem {i z : Nat} : z ∈ C i ↔ z ∈ A ∧ path z i es := by
    simp [C,reaches_spec]
  let add (i : Nat) := min (t+1 - width (R++L) es i) (A.length - width A es i)
  refine ⟨fun i => (C i).length + add i,?_,?_,?_,ord,clean,ins⟩
  · intro i _
    change width A es i + add i ≤ A.length
    have : width A es i ≤ A.length := width_le _ _ _
    unfold add
    omega
  · intro y hy
    have yv : y ∈ V := List.mem_append.mpr (.inl hy)
    let U := A.filter (fun z => reaches z y es && !decide ((z,y) ∈ es))
    have miss {z : Nat} : z ∈ U ↔ z ∈ A ∧ path z y es ∧ (z,y) ∉ es := by
      simp [U,reaches_spec]
    have left : (senders y es ++ U).Nodup := by
      refine List.nodup_append.mpr ⟨senders_nodup w.hf y,na.filter _,?_⟩
      intro x hx z hz eq
      subst z
      exact (miss.mp hz).2.2 (mem_senders.mp hx)
    have right : (senders y (Pair.induced es V) ++ C y).Nodup := by
      refine List.nodup_append.mpr ⟨senders_nodup hf y,na.filter _,?_⟩
      intro x hx z hz eq
      exact dis z (mem.mp hz).1 x (ins _ (mem_senders.mp hx)).1 eq.symm
    have pm := (List.perm_ext_iff_of_nodup left right).mpr (by
      intro z
      simp only [List.mem_append,mem_senders,miss,mem]
      constructor
      · rintro (e | ⟨ha,hp,_⟩)
        · rcases List.mem_append.mp (perm.mem_iff.mpr (w.hi _ e).1) with ha | hv
          · exact .inr ⟨ha,pathOfEdge e⟩
          · exact .inl (List.mem_filter.mpr ⟨e,decide_eq_true ⟨hv,yv⟩⟩)
        · exact .inr ⟨ha,hp⟩
      · rintro (e | ⟨ha,hp⟩)
        · exact .inl (sl.subset e)
        · by_cases edge : (z,y) ∈ es
          · exact .inl edge
          · exact .inr ⟨ha,hp,edge⟩)
    have eq := pm.length_eq
    rw [List.length_append,List.length_append] at eq
    change deg es y + (unseen es A y + add y) = _
    rw [← Nat.add_assoc]
    change _ = deg (induced es V) y + ((C y).length + add y)
    rw [← Nat.add_assoc]
    exact congrArg (· + add y) eq
  · intro i hi
    have iv := perm.mem_iff.mp (List.mem_append_right A hi)
    have bound : width (R++L) es i ≤ t+1 := (width_spec w.nd w.hi iv).mpr (w.cap i iv)
    have eq : width A es i + width V es i = width (R++L) es i := by
      simpa only [width,List.filter_append,List.length_append] using
        (perm.filter (fun z => reaches z i es)).length_eq
    refine ⟨V.filter (fun z => reaches z i es),fun z q => List.mem_filter.mpr
      ⟨source_mem ins hi q,(reaches_spec _ _ _).mpr (pathMono sl q)⟩,?_⟩
    change width V es i + (width A es i + add i) ≤ t+1
    unfold add
    omega

private theorem cut_diagonal (a b : Nat) :
    unitBound (a+b) (a+b) = unitBound a a + (b*a + unitBound b b) := by
  rw [diagonal_bound,diagonal_bound,diagonal_bound]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,List.range_succ,List.range_succ,List.sum_append,
      List.sum_append,List.sum_singleton,List.sum_singleton,Nat.succ_mul]
    omega

theorem strengthened_cut (w : Setup es L R t) (small : R.length ≤ t+1)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (bad : (L.map (room es R t)).sum + unitBound R.length R.length + δ ≤ (R.map (deg es)).sum)
    (p : (A++B).Perm R) (pos : 0 < A.length) :
    (L.map (room es A t)).sum + unitBound A.length A.length +
      (B.map (gain (R++L) es (t+1) A)).sum + δ ≤ (A.map (deg es)).sum := by
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := project_gain w p
  have len := p.length_eq
  rw [List.length_append] at len
  have sl : (Pair.induced es (B++L)).Sublist es := List.filter_sublist
  have nd : (A++(B++L)).Nodup := by
    rw [← List.append_assoc]
    exact (p.append_right L).symm.nodup w.nd
  have cost := pad_score (k:=unitBound B.length B.length) nd hi (List.Pairwise.sublist sl w.hf) hc
    (by omega) ds cap (fun _ _ u => mini u (by omega) (by omega))
  have same : L.map (credit (Pair.induced es (B++L)) L B [] A.length t) =
      L.map (credit es L B [] A.length t) := by
    apply List.map_congr_left
    intro i il
    have side : sends (Pair.induced es (B++L)) B i = sends es B i := by
      unfold sends
      congr 1
      apply List.filter_congr
      intro b hb
      simp [Pair.induced,hb,il]
    unfold credit
    rw [side,ord i il]
    rfl
  rw [same] at cost
  rw [← List.map_congr_left eq,sum_plus] at cost
  have rooms := room_step (A:=A) (B:=B) (F:=[]) w (by simpa using p)
  have eqr : room es (A++B) t = room es R t := by
    funext i
    unfold room sends
    rw [p.length_eq,(p.filter _).length_eq]
  rw [eqr] at rooms
  rw [← (p.map (deg es)).sum_nat,List.map_append,List.sum_append,← len,cut_diagonal] at bad
  omega


private theorem av_swap (R S : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => (S.map (f x)).sum)).sum =
    (S.map (fun y => (R.map (fun x => f x y)).sum)).sum := by
  induction R with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_plus]

private theorem av_pair (R : List Nat) (f : Nat → Nat → Nat) :
    (R.map (fun x => ((R.erase x).map (f x)).sum)).sum =
    (R.map (fun y => ((R.erase y).map (fun x => f x y)).sum)).sum := by
  have eq (g : Nat → Nat → Nat) :
      (R.map (fun i => g i i)).sum + (R.map (fun i => ((R.erase i).map (g i)).sum)).sum =
      (R.map (fun i => (R.map (g i)).sum)).sum := by
    rw [← sum_plus]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simpa using ((List.perm_cons_erase hi).map (g i)).sum_nat.symm
  have h := eq f
  rw [av_swap,← eq (fun x y => f y x)] at h
  exact Nat.add_left_cancel h


private theorem av_le (R : List Nat) (f g : Nat → Nat) (h : ∀ i ∈ R, f i ≤ g i) :
    (R.map f).sum ≤ (R.map g).sum := by
  induction R with
  | nil => simp
  | cons x R ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun i hi => h i (by simp [hi])))


theorem strengthened_total (w : Setup es L R t) (small : R.length ≤ t+1) (big : 2 ≤ R.length)
    (mini : SmallerLocal R.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum) :
    (R.length-1)*δ + totalFlex es L R t + load (R++L) es R (t+1) ≤
      unitBound R.length R.length := by
  have all := av_le R (fun x => (L.map (room es [x] t)).sum +
      ((R.erase x).map (gain (R++L) es (t+1) [x])).sum + δ) (deg es) (by
    intro x hx
    have p : ([x]++R.erase x).Perm R := (List.perm_cons_erase hx).symm
    have h := strengthened_cut w small mini (Nat.le_of_eq eq) p (by simp)
    simpa [show unitBound 1 1 = 0 by decide] using h)
  rw [sum_plus,sum_plus,singletons_room,List.map_const',List.sum_replicate_nat] at all
  have sw := av_pair R (fun x => gain (R++L) es (t+1) [x])
  rw [sw] at all
  have h := Nat.succ_mul (R.length-1) δ
  rw [show (R.length-1).succ = R.length by omega] at h
  unfold load
  omega

private theorem overlap_sum (es : History) (A B L : List Nat) (t : Nat) :
    (L.map (overlap es A B t)).sum + (L.map (room es (A++B) t)).sum =
      (L.map (room es A t)).sum + (L.map (room es B t)).sum := by
  rw [← sum_plus,← sum_plus]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have e : sends es (A++B) i = sends es A i + sends es B i := by
    simp [sends,List.filter_append]
  unfold overlap room
  rw [e,List.length_append]
  omega

/-- The hidden labels crossing any nontrivial cut in either direction
    and the extra marks available on that cut consume the same budget. -/
theorem strengthened_split (w : Setup es L R t) (small : R.length ≤ t+1)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum)
    (p : (A++B).Perm R) (pa : 0 < A.length) (pb : 0 < B.length) :
    δ + (B.map (gain (R++L) es (t+1) A)).sum + (A.map (gain (R++L) es (t+1) B)).sum +
      (L.map (overlap es A B t)).sum ≤ A.length * B.length := by
  have a := strengthened_cut w small mini (Nat.le_of_eq eq) p pa
  have b := strengthened_cut w small mini (Nat.le_of_eq eq)
    (List.perm_append_comm.trans p) pb
  have e : room es (A++B) t = room es R t := by
    funext i
    unfold room sends
    rw [p.length_eq,(p.filter _).length_eq]
  have sums := overlap_sum es A B L t
  rw [e] at sums
  rw [← (p.map (deg es)).sum_nat,List.map_append,List.sum_append,← p.length_eq,
    List.length_append,cut_diagonal,Nat.mul_comm B.length] at eq
  omega


private theorem singleton_overlap (es : History) (L R : List Nat) (t x : Nat) (hx : x ∈ R) :
    (L.map (overlap es [x] (R.erase x) t)).sum = flexAt es L R t x := by
  have p : ([x] ++ R.erase x).Perm R := (List.perm_cons_erase hx).symm
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih,overlap_eq]
    have same : sends es ([x]++R.erase x) i = sends es R i := (p.filter _).length_eq
    have sum : sends es R i = sends es [x] i + sends es (R.erase x) i := by
      rw [← same]
      simp only [sends,List.filter_append,List.length_append]
    have len : [x].length + (R.erase x).length = R.length := by
      rw [← List.length_append,p.length_eq]
    clear ih
    simp only [flexAt,room,same,p.length_eq,List.filter_cons]
    by_cases xi : (x,i) ∈ es
    · have a : sends es [x] i = 1 := by simp [sends,xi]
      rw [a]
      simp [xi]
    · have a : sends es [x] i = 0 := by simp [sends,xi]
      rw [a] at sum ⊢
      split <;> rename_i h <;> simp [xi] at h <;> simp only [List.length_cons,List.length_nil] at len ⊢ <;> omega

/-- In particular, each exceptional row separately has at most r-1
    positions for all incoming and outgoing indirect labels, available
    flexible marks and the global discrepancy combined. -/
theorem strengthened_point (w : Setup es L R t) (small : R.length ≤ t+1) (big : 2 ≤ R.length)
    (mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
      (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum)
    {x : Nat} (hx : x ∈ R) :
    δ + ((R.erase x).map (gain (R++L) es (t+1) [x])).sum + gain (R++L) es (t+1) (R.erase x) x +
      flexAt es L R t x ≤ R.length - 1 := by
  have p : ([x] ++ R.erase x).Perm R := (List.perm_cons_erase hx).symm
  have h := strengthened_split w small mini eq p (by simp) (by rw [List.length_erase_of_mem hx]; omega)
  rw [singleton_overlap es L R t x hx] at h
  simpa [List.length_erase_of_mem hx] using h


private theorem disjoint_prefix {V : List Nat} (nd : V.Nodup) :
    ∃ D : List Nat, (D++V).Nodup ∧ D.length = V.length := by
  refine ⟨List.range' (V.sum+1) V.length,
    List.nodup_append.mpr ⟨List.nodup_range',nd,?_⟩,List.length_range'⟩
  intro x hx y hy eq
  obtain ⟨i,_,e⟩ := List.mem_range'.mp hx
  have := (List.perm_cons_erase hy).sum_nat
  rw [List.sum_cons] at this
  omega

private theorem padded_total {r h : Nat} (b : Nat) (pos : 0 < h) :
    unitBound (r+b) (r+h) = unitBound r r + b*r + unitBound b h := by
  have diag : unitBound r (r+h) = unitBound r r := by
    unfold unitBound
    congr 1
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  have eq := Pair.shifted (r:=r) (t:=h-1) b
  rw [Nat.add_assoc,Nat.sub_add_cancel pos,diag] at eq
  exact eq

private theorem balance_padding {V : List Nat} {f u cost : Nat → Nat} {r : Nat}
    (h : ∀ i ∈ V, f i + r ≤ u i + cost i) :
    (V.map f).sum + V.length * r ≤ (V.map u).sum + (V.map cost).sum := by
  induction V with
  | nil => simp
  | cons i V ih =>
    have front := h i List.mem_cons_self
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Padding converts the excess above a width threshold into uniform
    excess while preserving the distinguished rows and all original
    outgoing edges. The new capacity is larger than the original list. -/
theorem pad_preserve {V L R : List Nat} {g : History} {h : Nat}
    (nd : V.Nodup) (hi : inside V g) (hf : fresh g) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows g L) :
    ∃ (fs : History) (T : List Nat) (t : Nat),
      Setup fs T R t ∧ R.length ≤ t+1 ∧ V.length ≤ t ∧
      (∃ tail : History, fs = g ++ tail ∧ ∀ i ∈ V, ∀ j, (i,j) ∉ tail) ∧
      (∃ D : List Nat, T.Perm (L++D) ∧ (∀ i ∈ D, i ∉ V)) ∧
      (∀ i ∈ L, room fs R t i = room g R (h-1) i) ∧
      (∀ i ∈ T, i ∉ V → ordinary fs T i + h ≤ t) ∧
      (∀ y, h - width V g y ≤ t+1 - width (R++T) fs y) ∧
      totalFlex g L R (h-1) ≤ totalFlex fs T R t ∧
      (∀ x ∈ R, flexAt g L R (h-1) x ≤ flexAt fs T R t x) ∧
      (R.map (deg g)).sum + (T.map (room fs R t)).sum ≤
        (R.map (deg fs)).sum + (L.map (room g R (h-1))).sum +
        (R.map fun i => width V g i - h).sum ∧
      g.length + unitBound (R.length+T.length) (t+1) ≤
        ((R++T).map (deg fs)).sum + unitBound V.length h + rowOverflow V g h := by
  obtain ⟨D,dn,dl⟩ := disjoint_prefix nd
  let d := fun i => D.length - (width V g i - h)
  have ds : ∀ i ∈ V, d i ≤ D.length := fun _ _ => Nat.sub_le _ _
  have cap : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧
      S.length + d i ≤ D.length+h := by
    intro i iv
    obtain ⟨S,cover,len⟩ := (width_spec nd hi iv).mp (Nat.le_refl _)
    have limit := width_le V g i
    exact ⟨S,cover,by unfold d; omega⟩
  obtain ⟨fs,fi,ff,fr,pm,clean,tail,total,inc⟩ :=
    pad_rows dn hi hf (by omega) ds cap p hc
  obtain ⟨T,w,perm,sum,size⟩ := local_setup (by omega) fi ff fr dn pm clean
  have card := p.length_eq
  rw [List.length_append] at card
  have sr (i : Nat) : sends fs R i = sends g R i := by
    obtain ⟨tail,rfl,ft⟩ := tail
    unfold sends
    congr 1
    exact List.filter_congr fun x hx => by simp [ft x (p.subset (List.mem_append_left L hx)) i]
  have rm (i : Nat) (il : i ∈ L) : room fs R (D.length+h-1) i = room g R (h-1) i := by
    have iv := p.subset (List.mem_append_right R il)
    have ub : width V g i ≤ deg g i + 1 := by
      apply (width_spec nd hi iv).mpr
      refine ⟨i::senders i g,?_,Nat.le_refl _⟩
      intro x hp
      by_cases ne : x = i
      · exact List.mem_cons.mpr (.inl ne)
      · exact List.mem_cons.mpr (.inr (mem_senders.mpr (hc x i il ne hp)))
    have eq := (degree_width nd hi hf iv).1
    have lim := width_le V g i
    unfold room
    rw [sr,inc i iv]
    unfold d
    omega
  refine ⟨fs,T,D.length+h-1,w,by omega,by omega,tail,
    ⟨D,perm,fun i id iv => (List.nodup_append.mp dn).2.2 i id i iv rfl⟩,rm,?_,?_,?_,?_,?_,?_⟩
  · intro i it old
    have iv := List.mem_append_right R it
    have id := (List.mem_append.mp (((perm.append_left R).trans pm).subset iv)).resolve_right old
    have sub : i :: senders i fs ⊆ D := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact id
      have edge := mem_senders.mp m
      apply (List.mem_append.mp (fi _ edge).1).resolve_right
      intro xv
      obtain ⟨tail,rfl,ft⟩ := tail
      exact old (hi _ ((List.mem_append.mp edge).resolve_right (ft x xv i))).2.1
    have dn' := List.nodup_cons.mpr
      ⟨fun m => (fi _ (mem_senders.mp m)).2.2 rfl,senders_nodup ff i⟩
    have le := dn'.length_le_of_subset sub
    rw [List.length_cons] at le
    have d : ordinary fs T i ≤ (senders i fs).length := List.length_filter_le _ _
    omega
  · obtain ⟨tail,rfl,ft⟩ := tail
    intro y
    have perm' := (perm.append_left R).trans pm
    have eq : width (R++T) (g++tail) y = width D (g++tail) y + width V (g++tail) y := by
      simpa only [width,List.filter_append,List.length_append] using
        (perm'.filter (fun z => reaches z y (g++tail))).length_eq
    have old : width V (g++tail) y = width V g y := by
      unfold width
      congr 1
      apply List.filter_congr
      intro x xv
      apply Bool.eq_iff_iff.mpr
      rw [reaches_spec,reaches_spec]
      exact ⟨Gate.restrict_path hi ft xv,pathMono (List.sublist_append_left _ _)⟩
    have := width_le D (g++tail) y
    omega
  · unfold totalFlex
    rw [(perm.map _).sum_nat,List.map_append,List.sum_append]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply av_le
    intro i il
    rw [rm i il,sr i]
    exact Nat.le_refl _
  · intro x hx
    have sub : L ⊆ T := fun i il => perm.symm.subset (List.mem_append_left D il)
    have ln := (List.nodup_append.mp (p.symm.nodup nd)).2.1
    apply List.Nodup.length_le_of_subset (ln.filter _)
    intro i hi
    obtain ⟨il,ok⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨sub il,?_⟩
    obtain ⟨tail,rfl,ft⟩ := tail
    simp only [rm i il,sr i,List.mem_append,ft x (p.subset (List.mem_append_left L hx)) i,or_false]
    exact ok
  · have count := balance_padding (V:=R) (f:=deg g) (u:=deg fs)
      (cost:=fun i => width V g i - h) (r:=D.length) (by
        intro i ir
        rw [inc i (p.subset (List.mem_append_left L ir))]
        unfold d
        omega)
    rw [(perm.map _).sum_nat,List.map_append,List.sum_append,List.map_congr_left rm]
    have ub := av_le D (room fs R (D.length+h-1)) (fun _ => R.length)
      (by intro x _; unfold room; omega)
    rw [List.map_const',List.sum_replicate_nat,Nat.mul_comm D.length] at ub
    omega
  have count := balance_padding (V:=V) (f:=deg g) (u:=deg fs)
    (cost:=fun i => width V g i - h) (r:=D.length) (by
      intro i iv
      rw [inc i iv]
      unfold d
      omega)
  rw [degree_sum_on nd hi] at count
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D.length+h),← size,← sum,
    List.length_append,padded_total _ pos,List.map_append,List.sum_append,total]
  unfold rowOverflow
  omega


/-- Below-threshold exceptional rows must also spend a unit for every
missing direct input from another exceptional row. -/
theorem estimate (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    ∃ d, k ≤ d ∧
    (R.map (deg es)).sum ≤ (L.map (room es R (h-1))).sum +
      (R.map fun i => width V es i - h).sum + unitBound R.length R.length + d ∧
    (R.length-1)*d + totalFlex es L R (h-1) + load V es R h ≤ unitBound R.length R.length ∧
    ∀ x ∈ R, d + ((R.erase x).map (gain V es h [x])).sum + gain V es h (R.erase x) x +
      flexAt es L R (h-1) x ≤
      R.length-1 := by
  obtain ⟨_,T,j,w,sm,_,⟨tail,rfl,ft⟩,_,_,_,spare,flex,one,degLimit,cost⟩ :=
    pad_preserve b.1 b.2.1 b.2.2.1 b.2.2.2.1 p hc
  have lim := room_finish w sm
  rw [List.map_append,List.sum_append] at cost
  have pos := b.2.2.2.2
  let d := (R.map (deg (es++tail))).sum -
    ((T.map (room (es++tail) R j)).sum + unitBound R.length R.length)
  have dk : k ≤ d := by unfold d; omega
  have e : (T.map (room (es++tail) R j)).sum + unitBound R.length R.length + d =
      (R.map (deg (es++tail))).sum := by unfold d; omega
  have big := four_or_more w sm (by unfold Local; omega)
  have sub : R ⊆ V := fun _ m => p.subset (List.mem_append_left L m)
  have more {A : List Nat} (sa : A ⊆ V) (y : Nat) :
      gain V es h A y ≤ gain (R++T) (es++tail) (j+1) A y := by
    have old : width A (es++tail) y = width A es y := by
      unfold width
      congr 1
      apply List.filter_congr
      intro x xa
      apply Bool.eq_iff_iff.mpr
      rw [reaches_spec,reaches_spec]
      exact ⟨Gate.restrict_path b.2.1 ft (sa xa),pathMono (List.sublist_append_left _ _)⟩
    unfold gain
    rw [old,unseen_tail b.2.1 ft sa y]
    have := spare y
    omega
  refine ⟨d,dk,by omega,?_,?_⟩
  · have a := strengthened_total w sm (by omega) prev e
    have le : load V es R h ≤ load (R++T) (es++tail) R (j+1) := by
      unfold load
      apply av_le
      intro y _
      apply av_le
      intro x hx
      exact more (by simpa using sub (List.mem_of_mem_erase hx)) _
    have := Nat.mul_le_mul_left (R.length-1) dk
    omega
  intro x hx
  have pt := strengthened_point w sm (by omega) prev e hx
  have sa : [x] ⊆ V := by simpa using sub hx
  have sb : R.erase x ⊆ V := fun _ m => sub (List.mem_of_mem_erase m)
  have le := av_le (R.erase x) _ _ (fun i _ => more sa i)
  have := more sb x
  have := one x hx
  omega

theorem actual (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    (R.length-1)*k + totalFlex es L R (h-1) + load V es R h ≤ unitBound R.length R.length ∧
    ∀ x ∈ R, k + ((R.erase x).map (gain V es h [x])).sum + gain V es h (R.erase x) x +
      flexAt es L R (h-1) x ≤
      R.length-1 := by
  obtain ⟨d,dk,_,all,each⟩ := estimate b p hc prev diff
  constructor
  · have := Nat.mul_le_mul_left (R.length-1) dk
    omega
  intro x hx
  have := each x hx
  omega

end RA.FourHidden
