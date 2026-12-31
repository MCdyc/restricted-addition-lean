import RestrictedAddition.AllocationCount
import RestrictedAddition.AllocationArithmetic
import RestrictedAddition.HiddenMarks

namespace RA.Grouped

variable {es : History} {L R : List Nat} {t : Nat} {M : Marks}

def Exposed (es : History) (R : List Nat) (x : Nat) : Prop :=
  x ∈ R ∧ ∃ v ∈ R, x ≠ v ∧ hidden es x v

/-- At equality all indirect-only labels sent from one exceptional
vertex to another originate at the unique top vertex. -/
structure Extreme (es : History) (L R : List Nat) (M : Marks) (a : Nat) : Prop where
  mem : a ∈ R
  top : deg es a + 1 = R.length + takeCount L M a
  rest : ∀ y ∈ R, y ≠ a → deg es y + 2 = R.length + takeCount L M y
  source : ∀ x, Exposed es R x → x = a

theorem allocation_bound (w : Setup es L R t) (m : Allocation es L R t M) :
    (R.map (deg es)).sum + 2*R.length ≤
      R.length*R.length + (L.map (room es R t)).sum + 1 ∧
    (R.length*R.length + (L.map (room es R t)).sum <
      (R.map (deg es)).sum + 2*R.length → ∃ a, Extreme es L R M a) := by
  obtain ⟨h,f⟩ := unique_top (f:=deg es) (g:=takeCount L M)
    (r:=R.length) (List.nodup_append.mp w.nd).1 (fun _ hx => mark_one w m hx)
    (fun _ hx _ hy ne => mark_two w m hx hy ne)
  rw [allocation_sum w m] at h f
  refine ⟨h,fun bad => ?_⟩
  obtain ⟨a,ha,top,rest⟩ := f bad
  refine ⟨a,ha,top,rest,?_⟩
  rintro x ⟨hx,v,hv,xv,hid⟩
  by_cases e : v = a
  · subst v
    have := hidden_one w m hx ha xv hid
    omega
  apply Classical.byContradiction
  intro ne
  have := hidden_two w m hx hv ha xv ne e hid
  have := rest v hv e
  omega

private theorem triangle (r : Nat) :
    unitBound r r + 2*r + unitBound (r-1) (r-1) = r*r + 1 ∨ r = 0 := by
  cases r with
  | zero => exact .inr rfl
  | succ r =>
    have d := unitBound_identity (Nat.le_refl (r+1))
    have s : unitBound (r+1) (r+1) = unitBound r r + r := by
      rw [diagonal_bound,diagonal_bound,List.range_succ,List.sum_append,List.sum_singleton]
    simp only [Nat.add_sub_cancel] at d ⊢
    left
    rw [Nat.mul_succ (r+1)]
    omega


/-- A global inequality together with the structure forced by equality. -/
theorem sharp_setup (w : Setup es L R t) (small : R.length ≤ t+1) :
    ((R++L).map (deg es)).sum ≤ unitBound (R.length+L.length) (t+1) +
      unitBound (R.length-1) (R.length-1) ∧
    (R ≠ [] → unitBound (R.length+L.length) (t+1) +
      unitBound (R.length-1) (R.length-1) ≤ ((R++L).map (deg es)).sum →
      ∀ M, Allocation es L R t M → ∃ a, Extreme es L R M a) := by
  rw [List.map_append,List.sum_append]
  have s := room_finish w small
  rcases triangle R.length with tri | zero
  · constructor
    · obtain ⟨N,g⟩ := allocate w
      have := (allocation_bound w g).1
      omega
    · intro _ eq N g
      exact (allocation_bound w g).2 (by omega)
  · have empty := List.length_eq_zero_iff.mp zero
    subst R
    simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add] at s ⊢
    exact ⟨by omega,fun h => (h rfl).elim⟩

theorem setup_for {n m : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (p : (R++L).Perm (List.range n)) (hc : CleanRows es L) :
    ∃ T, Setup es T R (m-1) ∧ T.Perm L ∧
      es.length = ((R++T).map (deg es)).sum ∧ n = R.length+T.length := by
  obtain ⟨T,u,ho⟩ := direct_order (W:=L) hi hf (fun x y _ h => hc x y h)
    (List.nodup_append.mp (p.symm.nodup List.nodup_range)).2.1
  have perm := (u.append_left R).trans p
  refine ⟨T,⟨?_,hf,perm.symm.nodup List.nodup_range,ho,fun x y h => hc x y (u.subset h),?_⟩,u,?_,?_⟩
  · intro e he
    obtain ⟨x,y,ne⟩ := hi _ he
    exact ⟨perm.symm.subset x,perm.symm.subset y,ne⟩
  · intro i h
    rw [Nat.sub_add_cancel hm]
    exact hr i (List.mem_range.mp (perm.subset h))
  · rw [(perm.map (deg es)).sum_nat]
    exact count_senders (n:=n) (fun e he => List.mem_range.mp (hi e he).2.1)
  · simpa using perm.length_eq.symm

end RA.Grouped

namespace RA
open Grouped

variable {es : History} {n m : Nat} {L R : List Nat}

theorem tri_le_tri {a b : Nat} (h : a ≤ b) :
    unitBound a a ≤ unitBound b b := by
  rw [diagonal_bound,diagonal_bound]
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [List.range_succ,List.sum_append]
    omega

/-- Use all singleton and pair inequalities simultaneously. -/
theorem uniform_all_pairs (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (p : (R++L).Perm (List.range n)) (hc : CleanRows es L) :
    es.length ≤ unitBound n m + unitBound (R.length-1) (R.length-1) := by
  by_cases sm : R.length ≤ m
  · obtain ⟨T,w,_,len,sz⟩ := setup_for hm hi hf hr p hc
    have s := (sharp_setup w (by omega)).1
    rw [Nat.sub_add_cancel hm, ← sz, ← len] at s
    exact s
  · exact Nat.le_trans (uniform_gap hm hi hf hr)
      (Nat.add_le_add_left (tri_le_tri (by omega)) _)

theorem uniform_allocation (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) :
    let r := (exceptions n es).length
    es.length ≤ unitBound n m + unitBound (r-1) (r-1) := by
  obtain ⟨L,p,hc⟩ := exceptional_split hi
  exact uniform_all_pairs hm hi hf hr p hc

theorem uniform_three_gap (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (few : (exceptions n es).length ≤ 3) :
    es.length ≤ unitBound n m + 1 := by
  exact Nat.le_trans (uniform_allocation hm hi hf hr)
    (Nat.add_le_add_left (tri_le_tri (b:=2) (by omega)) _)

end RA
