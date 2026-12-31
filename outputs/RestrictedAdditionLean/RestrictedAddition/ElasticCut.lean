import RestrictedAddition.ReducedCore

namespace RA
open Pair

/-- Retain one-way edges outside two prescribed families. A is charged
    to the sender's unused room, D to the receiver's excess width. -/
def trim (es : History) (A D : Nat → Nat → Bool) : History :=
  es.filter fun e => !reaches e.2 e.1 es && !(A e.1 e.2 || D e.1 e.2)

/-- Strong connectivity persists for every allowed simultaneous deletion. -/
def Elastic (V : List Nat) (es : History) (h : Nat) : Prop :=
  ∀ A D : Nat → Nat → Bool,
    (∀ x ∈ V, (V.filter (A x)).length ≤ h - width V es x) →
    (∀ y ∈ V, (V.filter (fun x => D x y)).length ≤ width V es y - h) →
    ∀ x ∈ V, ∀ y ∈ V, SameComponent (trim es A D) x y

/-- For an ordered partition Y followed by X, each x in X can pay
    for known Y labels as well as missing labels up to its spare room. -/
def tailBudget (V Y : List Nat) (es : History) (h x : Nat) : Nat :=
  min Y.length (width Y es x + (h - width V es x))

/-- The excess at a row in Y is reduced when its X labels are discarded. -/
def headBudget (V X : List Nat) (es : History) (h y : Nat) : Nat :=
  min (width X es y) (width V es y - h)

def ElasticCuts (V : List Nat) (es : History) (h : Nat) : Prop :=
  ∀ X Y : List Nat, (Y ++ X).Perm V → X ≠ [] → Y ≠ [] →
    (induced es X).length + (induced es Y).length +
      (X.map (tailBudget V Y es h)).sum + (Y.map (headBudget V X es h)).sum < es.length

variable {V X Y : List Nat} {es : History} {h : Nat}

namespace ElasticCuts

private theorem splitBound (x y : Nat) (pos : 0 < h) :
    let k := max 1 (h-y)
    unitBound (y+x) h = unitBound y h + x*(h-k) + unitBound x k := by
  by_cases hy : y < h
  · have eq := Pair.shifted (r:=y) (t:=h-y-1) x
    rw [show y+(h-y-1)+1=h by omega, show h-y-1+1=h-y by omega] at eq
    dsimp only
    rw [Nat.max_eq_right (by omega : 1 ≤ h-y),show h-(h-y)=y by omega]
    exact eq
  · have eq := Pair.saturated (r:=y) (t:=h-1) x (by omega)
    rw [Nat.sub_add_cancel pos] at eq
    have one : unitBound x 1 = 0 := by
      simp [unitBound,List.map_const',List.sum_replicate_nat]
    dsimp only
    rw [Nat.max_eq_left (by omega : h-y ≤ 1),one,Nat.add_zero]
    exact eq

private theorem add_rows {f g r : Nat → Nat} {k : Nat} (X : List Nat)
    (b : ∀ i ∈ X, f i + g i ≤ r i + k) :
    (X.map f).sum + (X.map g).sum ≤ (X.map r).sum + X.length * k := by
  induction X with
  | nil => simp
  | cons a T ih =>
    have hd := b a List.mem_cons_self
    have tl := ih fun i hi => b i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The two independent budgets fit in the change of threshold and
    the decrease in overflow. Widths use the original history throughout. -/
theorem account (es : History) (part : (Y++X).Perm V) (pos : 0 < h) :
    let k := max 1 (h-Y.length)
    rowOverflow X es k + (X.map (tailBudget V Y es h)).sum +
      rowOverflow Y es h + (Y.map (headBudget V X es h)).sum ≤
      rowOverflow V es h + X.length*(h-k) := by
  intro k
  have split (i : Nat) : width Y es i + width X es i = width V es i := by
    simpa only [width,List.filter_append,List.length_append] using
      (part.filter (fun j => reaches j i es)).length_eq
  let f := fun i => width V es i - h
  have total : (Y.map f).sum + (X.map f).sum = rowOverflow V es h := by
    simpa only [f,rowOverflow,List.map_append,List.sum_append] using (part.map f).sum_nat
  have bx : rowOverflow X es k + (X.map (tailBudget V Y es h)).sum ≤
      (X.map f).sum + X.length * (h-k) := by
    apply add_rows
    intro i ix
    have size := width_le Y es i
    have one : 0 < width X es i := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨ix,(reaches_spec i i es).mpr (pathRefl i es)⟩)
    have eq := split i
    unfold f k tailBudget
    omega
  have by' : rowOverflow Y es h + (Y.map (headBudget V X es h)).sum ≤
      (Y.map f).sum + Y.length * 0 := by
    apply add_rows
    intro i _
    have eq := split i
    unfold f headBudget
    omega
  rw [Nat.mul_zero] at by'
  omega

/-- A sufficient condition for combining any two bounds, including
    their separate error allowances. -/
theorem combine {j r : Nat} (pos : 0 < h) (part : (Y++X).Perm V)
    (fee : es.length ≤ (induced es X).length + (induced es Y).length +
      (X.map (tailBudget V Y es h)).sum + (Y.map (headBudget V X es h)).sum)
    (left : (induced es Y).length ≤ unitBound Y.length h + rowOverflow Y es h + j)
    (right : (induced es X).length ≤ unitBound X.length (max 1 (h-Y.length)) +
      rowOverflow X es (max 1 (h-Y.length)) + r) :
    es.length ≤ unitBound V.length h + rowOverflow V es h + j + r := by
  have pay := account es part pos
  have split := splitBound X.length Y.length pos
  dsimp only at pay split
  rw [← part.length_eq,List.length_append,split]
  omega

end ElasticCuts

theorem elasticCuts (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (minimal : ∀ (W : List Nat) (f : History) (k : Nat), W.length < V.length →
      W.Nodup → inside W f → fresh f → 0 < k →
      f.length ≤ unitBound W.length k + rowOverflow W f k) : ElasticCuts V es h := by
  intro X Y part xn yn
  have mini (W : List Nat) (k : Nat) (lt : W.length < V.length)
      (nw : W.Nodup) (pk : 0 < k) :
      (induced es W).length ≤ unitBound W.length k + rowOverflow W es k + 0 := by
    have hw : inside W (induced es W) := by
      intro e he
      obtain ⟨m,g⟩ := List.mem_filter.mp he
      exact ⟨(of_decide_eq_true g).1,(of_decide_eq_true g).2,(hi e m).2.2⟩
    have inc : (induced es W).Sublist es := List.filter_sublist
    exact Nat.le_trans (minimal W _ k lt nw hw (hf.sublist inc) pk)
      (Nat.add_le_add_left (MissingHunt.overflow_mono inc W k) _)
  obtain ⟨ny,nx,_⟩ := List.nodup_append.mp (part.symm.nodup nd)
  have px := List.length_pos_iff.mpr xn
  have py := List.length_pos_iff.mpr yn
  have len : Y.length + X.length = V.length := by
    simpa only [List.length_append] using part.length_eq
  apply Nat.lt_of_not_ge
  intro fee
  exact Nat.not_le_of_lt bad (ElasticCuts.combine pos part fee
    (mini Y h (by omega) ny pos) (mini X _ (by omega) nx (by omega)))

namespace ElasticCuts

private theorem sum_le (T : List Nat) {f g : Nat → Nat} (b : ∀ i ∈ T, f i ≤ g i) :
    (T.map f).sum ≤ (T.map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (b a List.mem_cons_self) (ih (fun i hi => b i (List.mem_cons_of_mem _ hi)))

private theorem filtered {T U : List Nat} (nd : T.Nodup) (p q : Nat → Bool)
    (inc : ∀ i ∈ T, p i → i ∈ U ∧ q i) :
    (T.filter p).length ≤ (U.filter q).length := by
  have nt : (T.filter p).Nodup := nd.filter _
  apply nt.length_le_of_subset
  intro i hi
  have mem := List.mem_filter.mp hi
  exact List.mem_filter.mpr (inc i mem.1 mem.2)

private theorem filter_or (T : List Nat) (p q : Nat → Bool) :
    (T.filter (fun i => p i || q i)).length ≤ (T.filter p).length + (T.filter q).length := by
  induction T with
  | nil => simp
  | cons x T ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp,hq] <;> omega

private def into (X : List Nat) (e : Edge) : Edge :=
  if e.1 ∈ X ∧ e.2 ∉ X then e.swap else e

/-- With no residual edges out of X, charge a crossing pair once,
    at its X endpoint if possible and otherwise at its Y endpoint. -/
theorem count (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (part : (Y++X).Perm V) {A D : Nat → Nat → Bool}
    (a : ∀ x ∈ V, (V.filter (A x)).length ≤ h - width V es x)
    (d : ∀ y ∈ V, (V.filter (fun x => D x y)).length ≤ width V es y - h)
    (sink : ∀ i ∈ X, ∀ j ∈ Y, (i,j) ∉ trim es A D) :
    es.length ≤ (induced es X).length + (induced es Y).length +
      (X.map (tailBudget V Y es h)).sum + (Y.map (headBudget V X es h)).sum := by
  obtain ⟨ny,nx,sep⟩ := List.nodup_append.mp (part.symm.nodup nd)
  have sx : X ⊆ V := fun _ hx => part.subset (List.mem_append_right _ hx)
  have sy : Y ⊆ V := fun _ hy => part.subset (List.mem_append_left _ hy)
  let P := fun x y => reaches y x es || A x y
  let Q := fun y x => reaches x y es && D x y
  let left := X.flatMap fun x => (Y.filter (P x)).map fun y => (y,x)
  let right := Y.flatMap fun y => (X.filter (Q y)).map fun x => (y,x)
  have llen : left.length ≤ (X.map (tailBudget V Y es h)).sum := by
    simp only [left,List.length_flatMap,List.length_map]
    apply sum_le
    intro x hx
    refine Nat.le_min.mpr ⟨List.length_filter_le _ _,?_⟩
    have b := filtered ny (A x) (A x) (U:=V) (fun _ hy z => ⟨sy hy,z⟩)
    exact Nat.le_trans (filter_or Y _ _) (Nat.add_le_add_left (Nat.le_trans b (a x (sx hx))) _)
  have rlen : right.length ≤ (Y.map (headBudget V X es h)).sum := by
    simp only [right,List.length_flatMap,List.length_map]
    apply sum_le
    intro y hy
    refine Nat.le_min.mpr ⟨?_,?_⟩
    · exact filtered nx (Q y) (fun x => reaches x y es) (U:=X)
        (fun _ hx z => ⟨hx,(Bool.and_eq_true _ _ |>.mp z).1⟩)
    · exact Nat.le_trans (filtered nx (Q y) (fun x => D x y)
        (fun _ hx z => ⟨sx hx,(Bool.and_eq_true _ _ |>.mp z).2⟩)) (d y (sy hy))
  have distinct : (es.map (into X)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp _ hf
    intro e f ef
    unfold into
    split <;> split
    · exact fun z => ef.1 (congrArg Prod.swap z)
    · exact fun z => ef.2 (congrArg Prod.swap z)
    · exact ef.2
    · exact ef.1
  have cover : es.map (into X) ⊆ induced es X ++ induced es Y ++ left ++ right := by
    intro e he
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := List.mem_map.mp he
    obtain ⟨iv,jv,_⟩ := hi _ mem
    rw [List.mem_append,List.mem_append,List.mem_append]
    rcases List.mem_append.mp (part.mem_iff.mpr iv) with iy | ix <;>
      rcases List.mem_append.mp (part.mem_iff.mpr jv) with jy | jx
    · left; left; right
      have ni : i ∉ X := fun z => sep i iy i z rfl
      simpa [into,ni,induced] using (show (i,j) ∈ es ∧ i ∈ Y ∧ j ∈ Y from ⟨mem,iy,jy⟩)
    · left; right
      have p : P j i := (Bool.or_eq_true _ _).mpr (.inl ((reaches_spec _ _ _).mpr (pathOfEdge mem)))
      have inL : (i,j) ∈ left := List.mem_flatMap.mpr
        ⟨j,jx,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨iy,p⟩,rfl⟩⟩
      simpa [into,jx] using inL
    · have nj : j ∉ X := fun z => sep j jy j z rfl
      have turn : into X (i,j) = (j,i) := by simp [into,ix,nj]
      rw [turn]
      by_cases p : P i j = true
      · exact .inl (.inr (List.mem_flatMap.mpr
          ⟨i,ix,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨jy,p⟩,rfl⟩⟩))
      have must : D i j = true := by
        apply Classical.byContradiction
        intro no
        apply sink i ix j jy
        have hp : reaches j i es = false ∧ A i j = false := by
          simpa [P] using p
        simp [trim,mem,hp.1,hp.2,Bool.eq_false_iff.mpr no]
      have q : Q j i := (Bool.and_eq_true _ _).mpr ⟨(reaches_spec _ _ _).mpr (pathOfEdge mem),must⟩
      exact .inr (List.mem_flatMap.mpr
        ⟨j,jy,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨ix,q⟩,rfl⟩⟩)
    · left; left; left
      simpa [into,jx,induced] using (show (i,j) ∈ es ∧ i ∈ X ∧ j ∈ X from ⟨mem,ix,jx⟩)
  have len := distinct.length_le_of_subset cover
  simp only [List.length_map,List.length_append] at len
  omega
end ElasticCuts

theorem ElasticCuts.strong (cuts : ElasticCuts V es h)
    (nd : V.Nodup) (hi : inside V es) (hf : fresh es) :
    Elastic V es h := by
  classical
  intro A D a d
  let g := trim es A D
  have step (x : Nat) (hx : x ∈ V) (y : Nat) (hy : y ∈ V) : Back g y x := by
    let p := fun i => decide (Back g i x)
    let X := V.filter p
    let Y := V.filter fun i => !p i
    have part : (Y++X).Perm V := List.perm_append_comm.trans (List.filter_append_perm p V)
    have mem (i : Nat) : i ∈ X ↔ i ∈ V ∧ Back g i x := by simp [X,p]
    have out (i : Nat) : i ∈ Y ↔ i ∈ V ∧ ¬Back g i x := by simp [Y,p]
    have xx := (mem x).mpr ⟨hx,.here⟩
    apply Classical.byContradiction
    intro no
    have yy := (out y).mpr ⟨hy,no⟩
    have strict := cuts X Y part (fun e => by simp [e] at xx) (fun e => by simp [e] at yy)
    apply Nat.not_le_of_lt strict
    apply ElasticCuts.count nd hi hf part a d
    intro i ix j jy e
    have prev : Back g j i := .prev e .here
    exact ((out j).mp jy).2 (prev.trans ((mem i).mp ix).2)
  exact fun x hx y hy => ⟨step x hx y hy,step y hy x hx⟩

theorem elasticStrong (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (minimal : ∀ (W : List Nat) (f : History) (k : Nat), W.length < V.length →
      W.Nodup → inside W f → fresh f → 0 < k →
      f.length ≤ unitBound W.length k + rowOverflow W f k) : Elastic V es h :=
  (elasticCuts nd hi hf pos bad minimal).strong nd hi hf

end RA
