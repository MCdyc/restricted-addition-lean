import RestrictedAddition.LowGroup
import RestrictedAddition.LargeClique

namespace RA.Realize
open Grouped Pair

variable {V L R K : List Nat} {es : History} {t δ x y j : Nat}

/-- At every step with two active endpoints, deactivate the sender.
The remaining vertices are independent and cover all initial labels. -/
theorem surviving_set (es : History) (B : List Nat) :
    ∃ A : List Nat, A ⊆ B ∧ (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬adj es i j) ∧
      ∀ i ∈ B, ∃ j ∈ A, path i j es := by
  induction es generalizing B with
  | nil => exact ⟨B,List.Subset.refl _,by simp [adj],fun i h => ⟨i,h,rfl⟩⟩
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    by_cases live : a ∈ B ∧ b ∈ B ∧ a ≠ b
    · let T := B.filter (fun x => decide (x ≠ a))
      have tb : T ⊆ B := List.filter_sublist.subset
      obtain ⟨A,sub,free,cov⟩ := ih T
      refine ⟨A,sub.trans tb,?_,?_⟩
      · intro i hi j hj ne edge
        have ia : i ≠ a := of_decide_eq_true (List.mem_filter.mp (sub hi)).2
        have ja : j ≠ a := of_decide_eq_true (List.mem_filter.mp (sub hj)).2
        exact free i hi j hj ne (by simpa [adj,ia,ja] using edge)
      · intro i hi
        by_cases ia : i = a
        · obtain ⟨j,hj,p⟩ := cov b (List.mem_filter.mpr ⟨live.2.1,decide_eq_true live.2.2.symm⟩)
          exact ⟨j,hj,.inr ⟨ia,p⟩⟩
        obtain ⟨j,hj,p⟩ := cov i (List.mem_filter.mpr ⟨hi,decide_eq_true ia⟩)
        exact ⟨j,hj,.inl p⟩
    obtain ⟨A,sub,free,cov⟩ := ih B
    refine ⟨A,sub,?_,?_⟩
    · intro i hi j hj ne edge
      simp only [adj,List.mem_cons,Prod.mk.injEq] at edge
      rcases edge with (⟨rfl,rfl⟩|e)|(⟨rfl,rfl⟩|e)
      · exact live ⟨sub hi,sub hj,ne⟩
      · exact free i hi j hj ne (.inl e)
      · exact live ⟨sub hj,sub hi,ne.symm⟩
      · exact free i hi j hj ne (.inr e)
    · intro i hi
      obtain ⟨j,hj,p⟩ := cov i hi
      exact ⟨j,hj,.inl p⟩

/-- If a clique C is completely paired with Y, and the label of one
point j of C never reaches Y, a single point of C sees all of C and Y.
No adjacency within Y and no ordering among the edges are required. -/
theorem clique_absorbs {C Y : List Nat} (hj : j ∈ C)
    (complete : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj es x y)
    (near : ∀ x ∈ C, ∀ y ∈ Y, adj es x y)
    (ban : ∀ y ∈ Y, ¬path j y es) :
    ∃ x ∈ C, ∀ y ∈ C++Y, path y x es := by
  obtain ⟨A,sub,free,cov⟩ := surviving_set es (C++Y)
  obtain ⟨x,hx,p⟩ := cov j (List.mem_append_left Y hj)
  have xc := (List.mem_append.mp (sub hx)).resolve_right (fun h => ban x h p)
  refine ⟨x,xc,?_⟩
  intro y hy
  obtain ⟨z,hz,reach⟩ := cov y hy
  by_cases eq : x = z
  · exact eq.symm ▸ reach
  apply False.elim
  apply free x hx z hz eq
  rcases List.mem_append.mp (sub hz) with h|h
  · exact complete x xc z h eq
  · exact near x xc z h

/-- Number of ordinary predecessors of j that miss at least one pair in R. -/
def blocked (es : History) (R : List Nat) (j i : Nat) :=
  if (i,j) ∈ es ∧ 0 < holes es R i then 1 else 0

private theorem split_in (es : History) (L R : List Nat) (j : Nat) :
    (L.filter (fun i => decide ((i,j) ∈ es ∧ holes es R i = 0))).length +
      (L.map (blocked es R j)).sum = sends es L j := by
  induction L with
  | nil => simp [sends]
  | cons i L ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases e : (i,j) ∈ es <;> by_cases z : holes es R i = 0 <;>
      simp [sends,blocked,e,z,show 0 < holes es R i ↔ holes es R i ≠ 0 by omega] at ih ⊢ <;> omega

/-- This estimate holds for every subset of R. Dropping a point
costs one unit on the left but can remove several missing pairs and
blocked predecessors on the right. -/
theorem clique_subset {A : List Nat} (w : Setup es L R t) (hj : j ∈ L)
    (an : A.Nodup) (sub : A ⊆ R) :
    ordinary es L j + A.length + (induced es A).length ≤
      t + unitBound A.length A.length + holes es A j + (L.map (blocked es A j)).sum := by
  obtain ⟨_,nl,sep⟩ := List.nodup_append.mp w.nd
  let K := j::A
  have kn : K.Nodup := List.nodup_cons.mpr ⟨fun jr => sep _ (sub jr) j hj rfl,an⟩
  have ksub : K ⊆ R++L := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact List.mem_append_right _ hj
    · exact List.mem_append_left _ (sub ha)
  have ins := Quad.inside_induced w.hi K
  have fr : fresh (induced es K) := w.hf.sublist List.filter_sublist
  obtain ⟨C,d,s,h,c,e⟩ := large_clique kn ins fr (j:=j) List.mem_cons_self
  let Y := L.filter (fun i => decide ((i,j) ∈ es ∧ holes es A i = 0))
  have yn : (C++Y).Nodup := by
    refine List.nodup_append.mpr ⟨d,nl.filter _,?_⟩
    intro a ha y hy eq
    obtain ⟨yl,p⟩ := List.mem_filter.mp hy
    obtain ⟨yj,_⟩ := of_decide_eq_true p
    rcases List.mem_cons.mp (s ha) with rfl|ar
    · exact (w.hi _ yj).2.2 eq.symm
    · exact sep _ (sub ar) y yl eq
  have all : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → adj es a b := by
    intro a ha b hb ne
    exact (e a ha b hb ne).imp (fun f => (List.mem_filter.mp f).1)
      (fun f => (List.mem_filter.mp f).1)
  have near : ∀ a ∈ C, ∀ y ∈ Y, adj es a y := by
    intro a ha y cy
    obtain ⟨_,p⟩ := List.mem_filter.mp cy
    obtain ⟨yj,hole⟩ := of_decide_eq_true p
    rcases List.mem_cons.mp (s ha) with rfl | ar
    · exact .inr yj
    apply Classical.byContradiction
    intro no
    have pos : 0 < holes es A y := List.length_filter_pos_iff.mpr
      ⟨a,ar,decide_eq_true ⟨fun ya => no (.inr ya),fun ay => no (.inl ay)⟩⟩
    omega
  have ban : ∀ y ∈ Y, ¬path j y es := by
    intro y cy back
    obtain ⟨yl,p⟩ := List.mem_filter.mp cy
    obtain ⟨yj,_⟩ := of_decide_eq_true p
    exact fresh_asymm w.hf (w.hi _ yj).2.2 yj (w.hc j y yl (w.hi _ yj).2.2.symm back)
  obtain ⟨x,hx,reach⟩ := clique_absorbs h all near ban
  obtain ⟨S,cov,sz⟩ := w.cap x (ksub (s hx))
  have bound : (C++Y).length ≤ S.length :=
    yn.length_le_of_subset (fun y hy => cov y (reach y hy))
  have count : Y.length + (L.map (blocked es A j)).sum = ordinary es L j := by
    rw [show Y.length + (L.map (blocked es A j)).sum = sends es L j from split_in es L A j]
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (nl.filter _) ((senders_nodup w.hf j).filter _)).mpr
    intro a
    simp [mem_senders,and_comm]
  have add := induced_add kn w.hi w.hf
  change (induced es K).length + holes es A j = (induced es A).length + A.length at add
  have eq : unitBound K.length K.length = unitBound A.length A.length + A.length := by
    rw [diagonal_bound,diagonal_bound]
    simp [K,List.range_succ]
  have len : K.length = A.length + 1 := rfl
  rw [List.length_append] at bound
  omega

theorem clique_receives (w : Setup es L R t) (hj : j ∈ L) :
    ordinary es L j + R.length + (induced es R).length ≤
      t + unitBound R.length R.length + holes es R j + (L.map (blocked es R j)).sum :=
  clique_subset w hj (List.nodup_append.mp w.nd).1 (List.Subset.refl _)

/-- A marked ordinary row imposes a lower bound on all the remaining
ordinary rows. At most one missing pair per predecessor is discounted. -/
theorem other_slots (w : Setup es L R t) (hj : j ∈ L)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum) :
    δ + ((L.erase j).map (fun i => holes es R i - blocked es R j i)).sum ≤
      ((L.erase j).map (extra es L R t)).sum := by
  have q := clique_receives w hj
  have p := Critical.discrepancy_total w eq
  have m := pair_bound (List.nodup_append.mp w.nd).1 (Quad.inside_induced w.hi R)
    (w.hf.sublist List.filter_sublist)
  have perm := List.perm_cons_erase hj
  have bj : blocked es R j j = 0 := by
    have ne : (j,j) ∉ es := fun h => (w.hi _ h).2.2 rfl
    simp [blocked,ne]
  have e : ((L.erase j).map (holes es R)).sum =
      ((L.erase j).map (fun i => holes es R i - blocked es R j i)).sum +
      ((L.erase j).map (blocked es R j)).sum := by
    rw [← sum_plus]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold blocked
    split <;> omega
  rw [(perm.map _).sum_nat,List.map_cons,List.sum_cons,bj] at q
  rw [(perm.map _).sum_nat,(perm.map _).sum_nat,List.map_cons,List.map_cons,
    List.sum_cons,List.sum_cons,e] at p
  unfold extra at *
  omega

theorem Critical.other_extra (c : Critical es L R t δ) (hj : j ∈ L) :
    δ + ((L.erase j).map (fun i => holes es R i - blocked es R j i)).sum ≤
      ((L.erase j).map (extra es L R t)).sum := other_slots c.setup hj c.eq

/-- No minimality assumption is needed. All extra contributions except
one can be paid by missing pairs, with one unit reserved per predecessor
having a missing pair. This proves the local bound. -/
theorem local_paid (w : Setup es L R t) (hj : j ∈ L)
    (pay : ((L.erase j).map (extra es L R t)).sum ≤
      ((L.erase j).map (fun i => holes es R i - blocked es R j i)).sum) :
    Local es L R t := by
  unfold Local
  apply Nat.le_of_not_lt
  intro bad
  let d := (R.map (deg es)).sum - ((L.map (room es R t)).sum + unitBound R.length R.length)
  have bound := other_slots w hj (δ:=d) (by unfold d; omega)
  unfold d at bound
  omega

theorem local_single_high (w : Setup es L R t) (hj : j ∈ L)
    (low : ∀ i ∈ L, i ≠ j → ordinary es L i + R.length ≤ t) :
    Local es L R t := by
  apply local_paid w hj
  have n := (List.nodup_append.mp w.nd).2.1
  have z : (L.erase j).map (extra es L R t) = (L.erase j).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨ne,il⟩ := n.mem_erase_iff.mp hi
    exact Nat.sub_eq_zero_of_le (low i il ne)
  rw [z,List.map_const',List.sum_replicate_nat,Nat.mul_zero]
  exact Nat.zero_le _

/-- No single ordinary row can be the only one above the ordinary indegree threshold. -/
theorem Critical.another_high (c : Critical es L R t δ) (hj : j ∈ L) :
    ∃ i ∈ L, i ≠ j ∧ t < ordinary es L i + R.length := by
  apply Classical.byContradiction
  intro no
  exact c.bad (local_single_high c.setup hj (fun i hi ne =>
    Nat.le_of_not_lt fun p => no ⟨i,hi,ne,p⟩))

theorem Critical.two_high (c : Critical es L R t δ) :
    ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ t < ordinary es L i + R.length ∧
      t < ordinary es L j + R.length := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil L c.nonempty
  obtain ⟨j,hj,_,high⟩ := c.another_high hu
  obtain ⟨i,hi,ne,high'⟩ := c.another_high hj
  exact ⟨i,hi,j,hj,ne,high',high⟩

end RA.Realize
