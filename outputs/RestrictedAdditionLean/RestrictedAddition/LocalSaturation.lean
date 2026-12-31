import RestrictedAddition.LocalMinimum
import RestrictedAddition.HiddenEdit

namespace RA.Realize
open Grouped

variable {L R : List Nat} {es fs : History} {t δ x y : Nat}

/-- Among local obstructions with a fixed distinguished list, threshold and
number of ordinary rows, take one with the most operations. -/
structure Saturated (es : History) (L R : List Nat) (t δ : Nat) : Prop
    extends Critical es L R t δ where
  maximal : ∀ {fs : History} {T : List Nat}, Setup fs T R t → T.length = L.length →
    ¬Local fs T R t → fs.length ≤ es.length

theorem Critical.saturate (c : Critical es L R t δ) :
    ∃ f T d, Saturated f T R t d ∧ T.length = L.length ∧ es.length ≤ f.length := by
  let N := unitBound (R++L).length (R++L).length
  obtain ⟨a,⟨f,T,rfl,w,eq,bad⟩,least⟩ := least_of_example
    (fun a => ∃ (f : History) (T : List Nat), N - f.length = a ∧
      Setup f T R t ∧ T.length = L.length ∧ ¬Local f T R t)
    ⟨_,es,L,rfl,c.setup,rfl,c.bad⟩
  have max {g : History} {U : List Nat} (h : Setup g U R t)
      (e : U.length = L.length) (b : ¬Local g U R t) : g.length ≤ f.length := by
    have bound : g.length ≤ N := by
      simpa only [N,List.length_append,e] using RA.pair_bound h.nd h.hi h.hf
    apply Nat.le_of_not_lt
    intro lt
    exact least (N-g.length) (by omega) ⟨g,U,rfl,h,e,b⟩
  let d := (R.map (deg f)).sum - ((T.map (room f R t)).sum + unitBound R.length R.length)
  unfold Local at bad
  refine ⟨f,T,d,⟨⟨w,c.small,by unfold d; omega,by unfold d; omega,c.mini,?_⟩,?_⟩,
    eq,max c.setup rfl c.bad⟩
  · intro g U u lt
    exact c.miniL u (by omega)
  · intro g U u e
    exact max u (e.trans eq)

namespace Saturated

private theorem map_le {S : List Nat} {f g : Nat → Nat}
    (le : ∀ i ∈ S, f i ≤ g i) : (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i S ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp le
    exact Nat.add_le_add head (ih tail)

/-- Any superhistory on these rows that stays clean and meets the original
capacity must have the same number of operations, regardless of the order. -/
theorem extension (s : Saturated es L R t δ) (sub : es ⊆ fs)
    (hi : inside (R++L) fs) (hf : fresh fs) (cl : CleanRows fs L)
    (cap : ∀ i ∈ R++L, width (R++L) fs i ≤ t+1) : fs.length ≤ es.length := by
  have nd := s.setup.nd
  obtain ⟨U,p,ord⟩ := direct_order hi hf (W:=L) (fun x y _ => cl x y)
    (List.nodup_append.mp nd).2.1
  have pp := p.append_left R
  have w : Setup fs U R t := by
    refine ⟨?_,hf,pp.symm.nodup nd,ord,fun x y h => cl x y (p.subset h),?_⟩
    · intro e he
      obtain ⟨a,b,n⟩ := hi e he
      exact ⟨pp.symm.subset a,pp.symm.subset b,n⟩
    · intro i h
      have h' := pp.subset h
      exact (width_spec nd hi h').mp (cap i h')
  have deg_le (i : Nat) : deg es i ≤ deg fs i :=
    (senders_nodup s.setup.hf i).length_le_of_subset
      (fun _ m => mem_senders.mpr (sub (mem_senders.mp m)))
  have le (i : Nat) : sends es R i ≤ sends fs R i := by
    unfold sends
    apply List.Nodup.length_le_of_subset ((List.nodup_append.mp nd).1.filter _)
    intro a m
    obtain ⟨ar,e⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨ar,decide_eq_true (sub (of_decide_eq_true e))⟩
  have bound (i : Nat) : room fs R t i ≤ room es R t i := by
    have := le i
    have := deg_le i
    unfold room
    omega
  have fee := map_le (S:=L) (fun i _ => bound i)
  have gain := map_le (S:=R) (fun i _ => deg_le i)
  apply s.maximal w p.length_eq
  unfold Local
  rw [(p.map _).sum_nat]
  have := s.eq
  have := s.pos
  omega

theorem reverse_missing (s : Saturated es L R t δ) (hx : x ∈ R++L)
    (hy : y ∈ R++L) (ne : x ≠ y) (no : ¬adj es x y)
    (available : width (R++L) es y ≤ t ∨ path x y es) : path y x es.reverse := by
  apply Classical.byContradiction
  intro nr
  obtain ⟨fs,p,hi,hf,step⟩ := insert_of_no_reverse s.setup.hi s.setup.hf hx hy ne no nr
  have sub : es ⊆ fs := fun _ h => p.symm.subset (List.mem_cons_of_mem _ h)
  have cl : CleanRows fs L := by
    intro i j hj diff h
    rcases step i j h with old|⟨rfl,rfl⟩
    · exact sub (s.setup.hc i j hj diff old)
    · exact p.symm.subset List.mem_cons_self
  have lim := s.extension sub hi hf cl (by
    intro i h
    by_cases iy : i = y
    · subst i
      rcases available with le|known
      · have := insert_width s.setup.nd step y
        rw [ite_eq_left rfl] at this
        omega
      obtain ⟨S,cv,sz⟩ := s.setup.cap y hy
      apply (width_spec s.setup.nd hi hy).mpr
      refine ⟨S,?_,sz⟩
      intro a ha
      rcases step a y ha with old|⟨rfl,_⟩
      · exact cv a old
      · exact cv _ known
    have b := (width_spec s.setup.nd s.setup.hi h).mpr (s.setup.cap i h)
    have a := insert_width s.setup.nd step i
    rw [ite_eq_right iy] at a
    omega)
  have len := p.length_eq
  rw [List.length_cons] at len
  omega

theorem ordinary_reverse (s : Saturated es L R t δ) (hx : x ∈ R++L)
    (hy : y ∈ L) (ne : x ≠ y) (no : ¬adj es x y) (free : deg es y < t) :
    path y x es.reverse := by
  have hv := List.mem_append_right R hy
  apply s.reverse_missing hx hv ne no
  left
  apply (width_spec s.setup.nd s.setup.hi hv).mpr
  refine ⟨y :: senders y es,?_,by rw [List.length_cons]; exact free⟩
  intro a h
  by_cases eq : a = y
  · simp [eq]
  exact List.mem_cons_of_mem _ (mem_senders.mpr (s.setup.hc a y hy eq h))

end Saturated
end RA.Realize
