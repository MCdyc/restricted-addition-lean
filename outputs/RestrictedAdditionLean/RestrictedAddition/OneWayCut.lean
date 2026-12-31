import RestrictedAddition.RemainingFour

namespace RA
open Pair

namespace OneWay

variable {B X Y : List Nat} {es : History} {h : Nat}

private def pointIn (X : List Nat) (e : Edge) : Edge :=
  if e.1 ∈ X ∧ e.2 ∉ X then e.swap else e

/-- Reorient each crossing pair towards X. The resulting list has no
duplicates, and every crossing pair is accounted for by a label in X. -/
private theorem count (hf : fresh es) (hi : inside B (induced es B)) (part : (Y++X).Perm B)
    (sep : ∀ i ∈ Y, i ∉ X)
    (sink : ∀ i ∈ X, ∀ j ∈ Y, (i,j) ∈ es → path j i es) :
    (induced es B).length ≤ (induced es X).length + (induced es Y).length +
      (X.map (width Y es)).sum := by
  let extra : History :=
    X.flatMap fun i => (Y.filter fun j => reaches j i es).map fun j => (j,i)
  have len : extra.length = (X.map (width Y es)).sum := by
    simp only [extra, List.length_flatMap,List.length_map]
    rfl
  have nd : ((induced es B).map (pointIn X)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp _ (hf.sublist (show (induced es B).Sublist es from List.filter_sublist))
    intro e f ef
    unfold pointIn
    split <;> split
    · exact fun h => ef.1 (congrArg Prod.swap h)
    · exact fun h => ef.2 (congrArg Prod.swap h)
    · exact ef.2
    · exact ef.1
  have ext (i j : Nat) (ix : i ∈ X) (jy : j ∈ Y) (p : path j i es) :
      (j,i) ∈ extra := by
    exact List.mem_flatMap.mpr ⟨i,ix,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨jy,(reaches_spec j i es).mpr p⟩,rfl⟩⟩
  have sub : (induced es B).map (pointIn X) ⊆ induced es X ++ induced es Y ++ extra := by
    intro e he
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := List.mem_map.mp he
    obtain ⟨ib,jb,_⟩ := hi _ mem
    have edge : (i,j) ∈ es := (List.mem_filter.mp mem).1
    rw [List.mem_append,List.mem_append]
    rcases List.mem_append.mp (part.mem_iff.mpr ib) with iy | ix <;>
      rcases List.mem_append.mp (part.mem_iff.mpr jb) with jy | jx
    · left; right
      simpa [pointIn,sep i iy,induced] using
        (show (i,j) ∈ es ∧ i ∈ Y ∧ j ∈ Y from ⟨edge,iy,jy⟩)
    · right
      simpa [pointIn,jx] using ext j i jx iy (pathOfEdge edge)
    · right
      simpa [pointIn,ix,sep j jy] using ext i j ix jy (sink i ix j jy edge)
    · left; left
      simpa [pointIn,jx,induced] using
        (show (i,j) ∈ es ∧ i ∈ X ∧ j ∈ X from ⟨edge,ix,jx⟩)
  simpa only [List.length_map,List.length_append,len] using nd.length_le_of_subset sub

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

private theorem inducedInside (hi : inside B es) (X : List Nat) :
    inside X (induced es X) := by
  intro e he
  obtain ⟨m, h⟩ := List.mem_filter.mp he
  exact ⟨(of_decide_eq_true h).1, (of_decide_eq_true h).2, (hi e m).2.2⟩

private theorem narrow (nd : X.Nodup) (es : History) (i : Nat) :
    width X (induced es X) i ≤ width X es i := by
  have hn : (X.filter (fun j => reaches j i (induced es X))).Nodup := nd.filter _
  unfold width
  apply hn.length_le_of_subset
  intro j hj
  obtain ⟨jx,p⟩ := List.mem_filter.mp hj
  have sl : (induced es X).Sublist es := List.filter_sublist
  exact List.mem_filter.mpr ⟨jx,(reaches_spec j i es).mpr
    (pathMono sl ((reaches_spec _ _ _).mp p))⟩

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

/-- Charging the crossing edges at X is affordable at the smaller
threshold. Vertices in Y are simply charged at the original threshold. -/
private theorem account (es : History) (part : (Y++X).Perm B) (pos : 0 < h) :
    let k := max 1 (h-Y.length)
    rowOverflow X es k + (X.map (width Y es)).sum +
      rowOverflow Y es h ≤ rowOverflow B es h + X.length*(h-k) := by
  intro k
  have split (i : Nat) : width Y es i + width X es i = width B es i := by
    simpa only [width,List.filter_append,List.length_append] using
      (part.filter (fun j => reaches j i es)).length_eq
  let f := fun i => width B es i - h
  have total : (Y.map f).sum + (X.map f).sum = rowOverflow B es h := by
    simpa only [f,rowOverflow,List.map_append,List.sum_append] using (part.map f).sum_nat
  have bx : rowOverflow X es k + (X.map (width Y es)).sum ≤
      (X.map f).sum + X.length * (h-k) := by
    apply add_rows
    intro i ix
    have size := width_le Y es i
    have one : 0 < width X es i := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨ix,(reaches_spec i i es).mpr (pathRefl i es)⟩)
    have eq := split i
    unfold f k
    omega
  have by' : rowOverflow Y es h + (Y.map (fun _ => 0)).sum ≤
      (Y.map f).sum + Y.length * 0 := by
    apply add_rows
    intro i _
    have eq := split i
    unfold f
    omega
  omega

/-- Bound the internal edges of a set whose cut can all be charged
to X. Paths are always computed in the ambient history. -/
theorem partition_bound {es : History} {B X : List Nat} {h : Nat}
    (nd : B.Nodup) (hf : fresh es) (loop : ∀ e ∈ es, e.1 ≠ e.2) (pos : 0 < h)
    (minimal : ∀ (V : List Nat) (k : Nat), V ⊆ B → V.length < B.length → V.Nodup → 0 < k →
      (induced es V).length ≤ unitBound V.length k + rowOverflow V es k)
    (sub : X ⊆ B) (ne : X ≠ []) (proper : ∃ y ∈ B, y ∉ X)
    (no : ∀ x ∈ X, ∀ y ∈ B, y ∉ X → (x,y) ∈ es → path y x es) :
    (induced es B).length ≤ unitBound B.length h + rowOverflow B es h := by
  have hi : inside B (induced es B) := by
    intro e he
    obtain ⟨m, h⟩ := List.mem_filter.mp he
    exact ⟨(of_decide_eq_true h).1, (of_decide_eq_true h).2, loop e m⟩
  let p := fun i => decide (i ∈ X)
  let S := B.filter p
  let T := B.filter fun i => !p i
  have part : (T++S).Perm B := List.perm_append_comm.trans (List.filter_append_perm p B)
  have s (i : Nat) : i ∈ S ↔ i ∈ X := by
    simp only [S,p,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun ix => ⟨sub ix,ix⟩⟩
  have t (i : Nat) : i ∈ T ↔ i ∈ B ∧ i ∉ X := by simp [T,p]
  have sink (i : Nat) (is' : i ∈ S) (j : Nat) (jt : j ∈ T)
      (e : (i,j) ∈ es) : path j i es := by
    obtain ⟨jb,jx⟩ := (t j).mp jt
    exact no i ((s i).mp is') j jb jx e
  have sep (i : Nat) (it : i ∈ T) (is' : i ∈ S) : False :=
    ((t i).mp it).2 ((s i).mp is')
  have ps : 0 < S.length := by
    obtain ⟨i,ix⟩ := List.exists_mem_of_ne_nil X ne
    exact List.length_pos_of_mem ((s i).mpr ix)
  obtain ⟨j,jb,jx⟩ := proper
  have pt := List.length_pos_of_mem ((t j).mpr ⟨jb,jx⟩)
  have len : T.length + S.length = B.length := by
    simpa only [List.length_append] using part.length_eq
  have bS := minimal S (max 1 (h-T.length)) List.filter_sublist.subset
    (by omega) (nd.filter _) (by omega)
  have bT := minimal T h List.filter_sublist.subset (by omega) (nd.filter _) pos
  have charge := account es part pos
  have cnt := count hf hi part sep sink
  have split := splitBound S.length T.length pos
  rw [← len]
  dsimp only at charge split
  omega

/-- Add the two bounds on the induced histories. The widths on every
side are computed in the ambient history, keeping all return paths. -/
theorem combine {k j : Nat} (nd : B.Nodup) (hf : fresh es)
    (loop : ∀ e ∈ es, e.1 ≠ e.2) (pos : 0 < h) (part : (Y++X).Perm B)
    (sink : ∀ i ∈ X, ∀ l ∈ Y, (i,l) ∈ es → path l i es)
    (left : (induced es Y).length ≤ unitBound Y.length h + rowOverflow Y es h + k)
    (right : (induced es X).length ≤ unitBound X.length (max 1 (h-Y.length)) +
      rowOverflow X es (max 1 (h-Y.length)) + j) :
    (induced es B).length ≤ unitBound B.length h + rowOverflow B es h + k + j := by
  have hi : inside B (induced es B) := by
    intro e he
    obtain ⟨m, q⟩ := List.mem_filter.mp he
    exact ⟨(of_decide_eq_true q).1,(of_decide_eq_true q).2,loop e m⟩
  have sep (i : Nat) (iy : i ∈ Y) (ix : i ∈ X) : False :=
    (List.nodup_append.mp (part.symm.nodup nd)).2.2 _ iy _ ix rfl
  have cnt := count hf hi part sep sink
  have charge := account es part pos
  have split := splitBound X.length Y.length pos
  dsimp only at charge split
  rw [← part.length_eq,List.length_append,split]
  omega

/-- It is enough to pay for crossing edges collectively. This bound
does not require matching each individual edge to its own return path. -/
theorem aggregate (pos : 0 < h) (part : (Y++X).Perm B)
    (fee : es.length ≤ (induced es X).length + (induced es Y).length +
      (X.map (width Y es)).sum)
    (left : (induced es Y).length ≤ unitBound Y.length h + rowOverflow Y es h)
    (right : (induced es X).length ≤ unitBound X.length (max 1 (h-Y.length)) +
      rowOverflow X es (max 1 (h-Y.length))) :
    es.length ≤ unitBound B.length h + rowOverflow B es h := by
  have charge := account es part pos
  have split := splitBound X.length Y.length pos
  dsimp only at charge split
  rw [← part.length_eq,List.length_append,split]
  omega

end OneWay

/-- A minimum-order counterexample is strongly connected even after
discarding each edge whose tail knows the head at the end. -/
theorem one_way_cut {B X : List Nat} {es : History} {h : Nat}
    (nd : B.Nodup) (hi : inside B es) (hf : fresh es) (pos : 0 < h)
    (bad : unitBound B.length h + rowOverflow B es h < es.length)
    (minimal : ∀ (V : List Nat) (g : History) (k : Nat), V.length < B.length →
      V.Nodup → inside V g → fresh g → 0 < k →
      g.length ≤ unitBound V.length k + rowOverflow V g k)
    (sub : X ⊆ B) (ne : X ≠ []) (proper : ∃ y ∈ B, y ∉ X) :
    ∃ x ∈ X, ∃ y ∈ B, y ∉ X ∧ (x,y) ∈ es ∧ ¬path y x es := by
  apply Classical.byContradiction
  intro no
  have mini (V : List Nat) (k : Nat) (_ : V ⊆ B) (lt : V.length < B.length)
      (nv : V.Nodup) (pk : 0 < k) :
      (induced es V).length ≤ unitBound V.length k + rowOverflow V es k := by
    have bound := minimal V (induced es V) k lt nv (OneWay.inducedInside hi V)
      (hf.sublist List.filter_sublist) pk
    have narrow : rowOverflow V (induced es V) k + (V.map (fun _ => 0)).sum ≤
        rowOverflow V es k + V.length * 0 := by
      apply OneWay.add_rows
      intro i _
      have := OneWay.narrow nv es i
      omega
    omega
  have cut := OneWay.partition_bound nd hf (fun e he => (hi e he).2.2) pos mini sub ne proper
    (fun i ix j jb jx e => Classical.byContradiction fun n => no ⟨i,ix,j,jb,jx,e,n⟩)
  have eq : induced es B = es := List.filter_eq_self.mpr fun e he =>
    decide_eq_true ⟨(hi e he).1,(hi e he).2.1⟩
  rw [eq] at cut
  exact Nat.not_le_of_lt bad cut

/-- In a minimum-order violation, the crossing pairs strictly outnumber
all incidences of Y-labels in final X-rows, including indirect ones. -/
theorem strict_cut {B X Y : List Nat} {es : History} {h : Nat}
    (nd : B.Nodup) (hi : inside B es) (hf : fresh es) (pos : 0 < h)
    (bad : unitBound B.length h + rowOverflow B es h < es.length)
    (minimal : ∀ (V : List Nat) (g : History) (k : Nat), V.length < B.length →
      V.Nodup → inside V g → fresh g → 0 < k →
      g.length ≤ unitBound V.length k + rowOverflow V g k)
    (part : (Y++X).Perm B) (xn : X ≠ []) (yn : Y ≠ []) :
    (Pair.induced es X).length + (Pair.induced es Y).length +
      (X.map (width Y es)).sum < es.length := by
  have mini (V : List Nat) (k : Nat) (lt : V.length < B.length)
      (nv : V.Nodup) (pk : 0 < k) :
      (induced es V).length ≤ unitBound V.length k + rowOverflow V es k := by
    have bound := minimal V (induced es V) k lt nv (OneWay.inducedInside hi V)
      (hf.sublist List.filter_sublist) pk
    have narrow : rowOverflow V (induced es V) k + (V.map (fun _ => 0)).sum ≤
        rowOverflow V es k + V.length * 0 := by
      apply OneWay.add_rows
      intro i _
      have := OneWay.narrow nv es i
      omega
    omega
  obtain ⟨ny,nx,_⟩ := List.nodup_append.mp (part.symm.nodup nd)
  have px := List.length_pos_iff.mpr xn
  have py := List.length_pos_iff.mpr yn
  have len : Y.length + X.length = B.length := by
    simpa only [List.length_append] using part.length_eq
  have bx := mini X (max 1 (h-Y.length)) (by omega) nx (by omega)
  have by' := mini Y h (by omega) ny pos
  have charge := OneWay.account es part pos
  have split := OneWay.splitBound X.length Y.length pos
  dsimp only at charge split
  rw [← len, split] at bad
  omega

end RA
