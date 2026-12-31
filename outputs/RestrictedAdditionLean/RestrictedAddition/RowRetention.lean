import RestrictedAddition.LocalDelete
import RestrictedAddition.LocalMinimum

namespace RA.Realize
open Grouped

variable {L T R B : List Nat} {es : History} {t x δ : Nat}

private theorem sum_mono {S : List Nat} {f g : Nat → Nat}
    (h : ∀ i ∈ S, f i ≤ g i) : (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i S ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem sum_prefix (nd : T.Nodup) {q : Nat} (small : q ≤ T.length)
    {f g : Nat → Nat} (h : ∀ i ∈ T, f i ≤ g i)
    (hh : ∀ i ∈ T, T.idxOf i < q → f i + 1 ≤ g i) :
    (T.map f).sum + q ≤ (T.map g).sum := by
  have a : ((T.take q).map (fun i => f i + 1)).sum ≤ ((T.take q).map g).sum := by
    apply sum_mono
    intro i hi
    apply hh i (List.mem_of_mem_take hi)
    obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp hi
    rw [nd.idxOf_getElem]
    omega
  rw [sum_plus,List.map_const',List.sum_replicate_nat,List.length_take,
    Nat.min_eq_left small,Nat.mul_one] at a
  have b := sum_mono (S:=T.drop q) (f:=f) (g:=g)
    (fun i hi => h i (List.mem_of_mem_drop hi))
  rw [← List.take_append_drop q T,List.map_append,List.sum_append,
      List.map_append,List.sum_append]
  omega

/-- Moving an ordinary row x into the distinguished set can never
increase the local discrepancy. The earlier ordinary rows, up to the
available capacity, each pay one unit of the change in the room sum. -/
theorem promote_cost (w : Setup es T B t) (small : B.length ≤ t)
    (p : (x::B).Perm R) (u : T.Perm (x::L)) :
    deg es x + (T.map (room es B t)).sum + unitBound B.length B.length ≤
      (L.map (room es R t)).sum + unitBound R.length R.length := by
  have xt : x ∈ T := u.symm.subset List.mem_cons_self
  have nd := (List.nodup_append.mp w.nd).2.1
  have ord (i) (it : i ∈ T) : ordinary es T i ≤ T.idxOf i :=
    order_predecessors nd w.ho w.hf it (fun h => (w.hi _ h).2.2 rfl)
  have card : R.length = B.length + 1 := p.length_eq.symm
  have num (i) : sends es R i = sends es B i + (if (x,i) ∈ es then 1 else 0) := by
    unfold sends
    rw [← (p.filter _).length_eq]
    by_cases e : (x,i) ∈ es <;> simp [e]
  let q := min (t - B.length) (T.idxOf x + 1)
  have qle : q ≤ T.length := by
    have := List.idxOf_lt_length_of_mem xt
    unfold q
    omega
  have cost : deg es x + room es R t x ≤ B.length + q := by
    have iv := List.mem_append_right B xt
    have := (degree_width w.nd w.hi w.hf iv).1
    have := (width_spec w.nd w.hi iv).mpr (w.cap x iv)
    have := degree_parts w x
    have := ord x xt
    have := num x
    have := (show sends es B x ≤ B.length from List.length_filter_le _ _)
    unfold room q
    omega
  have inc : (T.map (room es B t)).sum + q ≤ (T.map (room es R t)).sum := by
    apply sum_prefix nd qle
    · intro i _
      have h := num i
      unfold room
      split at h <;> omega
    intro i hi before
    have ne : (x,i) ∉ es := by
      intro edge
      have := order_lt nd w.ho xt hi (w.hi _ edge).2.2 edge
      unfold q at before
      omega
    have val := num i
    rw [ite_eq_right ne] at val
    have le : sends es B i ≤ B.length := List.length_filter_le _ _
    have := ord i hi
    have := degree_parts w i
    unfold q at before
    unfold room
    omega
  rw [(u.map (room es R t)).sum_nat,List.map_cons,List.sum_cons] at inc
  rw [card,diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]
  omega

/-- Any distinguished row whose incoming labels are direct can be
demoted without losing any of the discrepancy. -/
theorem demote (w : Setup es L R t) (small : R.length ≤ t+1)
    (hx : x ∈ R) (clean : ∀ y, y ≠ x → path y x es → (y,x) ∈ es) :
    ∃ T, T.Perm (x::L) ∧ Setup es T (R.erase x) t ∧
      deg es x + (T.map (room es (R.erase x) t)).sum +
        unitBound (R.erase x).length (R.erase x).length ≤
      (L.map (room es R t)).sum + unitBound R.length R.length := by
  have p := (List.perm_cons_erase hx).symm
  have a : (R.erase x ++ x::L).Perm (R++L) :=
    List.perm_middle.trans (p.append_right L)
  have cl : CleanRows es (x::L) := by
    intro y z hz ne hit
    rcases List.mem_cons.mp hz with rfl|m
    · exact clean y ne hit
    · exact w.hc y z m ne hit
  obtain ⟨T,z,u,_⟩ := local_setup (Nat.zero_lt_succ t) w.hi w.hf w.cap w.nd a cl
  change Setup es T (R.erase x) t at z
  refine ⟨T,u,z,promote_cost z ?_ p u⟩
  rw [List.length_erase_of_mem hx]
  omega

theorem Critical.hidden_row (c : Critical es L R t δ) (hx : x ∈ R) :
    ∃ y ∈ R++L, y ≠ x ∧ path y x es ∧ (y,x) ∉ es := by
  apply Classical.byContradiction
  intro no
  have clean (y) (ne : y ≠ x) (hit : path y x es) : (y,x) ∈ es :=
    Classical.byContradiction fun absent =>
      no ⟨y,source_mem c.setup.hi (List.mem_append_left L hx) hit,ne,hit,absent⟩
  obtain ⟨T,_,w,cost⟩ := demote c.setup c.small hx clean
  have size := c.small
  have pos := List.length_pos_of_mem hx
  have less : (R.erase x).length < R.length := by rw [List.length_erase_of_mem hx]; omega
  have good := c.mini w (by omega) less
  have eq := c.eq
  rw [((List.perm_cons_erase hx).map (deg es)).sum_nat,List.map_cons,List.sum_cons] at eq
  have := c.pos
  omega

/-- A minimal local counterexample cannot have extra distinguished rows.
This identification does not require a loss in the original history. -/
theorem Critical.actual (c : Critical es L R t δ) {n : Nat}
    (sub : R++L ⊆ List.range n) : (exceptions n es).Perm R := by
  have hi : inside (List.range n) es := fun e he =>
    ⟨sub (c.setup.hi e he).1,sub (c.setup.hi e he).2.1,(c.setup.hi e he).2.2⟩
  obtain ⟨_,p,_⟩ := split_exceptions c.setup.nd sub c.setup.hi
  have nd := (List.nodup_append.mp c.setup.nd).1
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).mpr
  intro i
  constructor
  · intro h
    have mem : i ∈ R++L := p.subset (List.mem_append_left _ h)
    refine (List.mem_append.mp mem).resolve_right ?_
    intro il
    obtain ⟨im,notreg⟩ := List.mem_filter.mp h
    have reg := (regular_spec hi (List.mem_range.mp im)).mpr (fun y => c.setup.hc y _ il)
    simp [reg] at notreg
  · intro h
    have im := sub (List.mem_append_left _ h)
    obtain ⟨y,_,ne,hit,no⟩ := c.hidden_row h
    refine List.mem_filter.mpr ⟨im,?_⟩
    simp
    exact Bool.eq_false_iff.mpr fun reg =>
      no ((regular_spec hi (List.mem_range.mp im)).mp reg y ne hit)

end RA.Realize
