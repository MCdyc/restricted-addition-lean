import RestrictedAddition.StrictExample

namespace RA.StrictExample
open Pair Grouped

variable {a b c d : Nat} {g : History}

private theorem walk2 (bc : (b,c) ∈ g) (ne : a ≠ b)
    (ord : g.idxOf (a,b) ≤ g.idxOf (b,c)) : path a c g := by
  induction g with
  | nil => contradiction
  | cons e g ih =>
    simp only [List.idxOf_cons,beq_iff_eq] at ord
    have n : e ≠ (b,c) := by
      intro eq
      simp [eq,Ne.symm ne] at ord
    have nxt := (List.mem_cons.mp bc).resolve_left (Ne.symm n)
    by_cases eq : e = (a,b)
    · subst e
      exact .inr ⟨rfl,pathOfEdge nxt⟩
    · simp only [ite_eq_right eq,ite_eq_right n] at ord
      exact .inl (ih nxt (by omega))

private theorem walk3 (cd : (c,d) ∈ g) (ne : a ≠ b) (nd : b ≠ c)
    (u : g.idxOf (a,b) ≤ g.idxOf (b,c)) (v : g.idxOf (b,c) ≤ g.idxOf (c,d)) :
    path a d g := by
  induction g with
  | nil => contradiction
  | cons e g ih =>
    simp only [List.idxOf_cons,beq_iff_eq] at u v
    have n : e ≠ (b,c) := by
      intro eq
      simp [eq,Ne.symm ne] at u
    have m : e ≠ (c,d) := by
      intro eq
      simp [eq,Ne.symm nd] at v
    have nxt := (List.mem_cons.mp cd).resolve_left (Ne.symm m)
    simp only [ite_eq_right n,ite_eq_right m] at v
    by_cases eq : e = (a,b)
    · subst e
      exact .inr ⟨rfl,walk2 (a:=b) nxt nd (by omega)⟩
    · simp only [ite_eq_right eq,ite_eq_right n] at u
      exact .inl (ih nxt (by omega) (by omega))

private theorem forbidden (p : g.Perm es)
    (sub : ∀ x y, path x y g → path x y es)
    (a b c : Nat) (bc : (b,c) ∈ es) (ne : a ≠ b) (miss : reaches a c es = false) :
    g.idxOf (b,c) < g.idxOf (a,b) := by
  apply Nat.lt_of_not_ge
  intro bad
  have h := sub a c (walk2 (p.mem_iff.mpr bc) ne bad)
  exact Bool.false_ne_true (miss.symm.trans ((reaches_spec _ _ _).mpr h))

/-- Every permutation with no new paths retains all six indirect labels. -/
theorem fixed (p : g.Perm es) (sub : ∀ x y, path x y g → path x y es) :
    ∀ x ∈ V, ∀ y ∈ V, path x y es → path x y g := by
  have before := forbidden p sub
  have a := before 2 6 4 (by decide) (by decide) (by decide +kernel)
  have b := before 4 2 6 (by decide) (by decide) (by decide +kernel)
  have c := before 7 0 5 (by decide) (by decide) (by decide +kernel)
  have d := before 1 7 0 (by decide) (by decide) (by decide +kernel)
  have e := before 4 1 7 (by decide) (by decide) (by decide +kernel)
  have f := before 5 4 1 (by decide) (by decide) (by decide +kernel)
  have h := before 1 6 4 (by decide) (by decide) (by decide +kernel)
  have i := before 4 1 6 (by decide) (by decide) (by decide +kernel)
  have j := before 0 3 1 (by decide) (by decide) (by decide +kernel)
  have k := before 4 3 7 (by decide) (by decide) (by decide +kernel)
  have l := before 6 4 3 (by decide) (by decide) (by decide +kernel)
  have m := before 0 5 6 (by decide) (by decide) (by decide +kernel)
  have n := before 5 4 3 (by decide) (by decide) (by decide +kernel)
  have o := before 3 5 4 (by decide) (by decide) (by decide +kernel)
  have q := before 3 1 6 (by decide) (by decide) (by decide +kernel)
  have u : g.idxOf (6,4) < g.idxOf (5,6) := by
    apply Nat.lt_of_not_ge
    intro hu
    have a' := sub 5 1 (walk3 (c:=4) (p.mem_iff.mpr (by decide)) (by decide)
      (by decide) hu (by omega))
    exact (show reaches 5 1 es ≠ true by decide +kernel) ((reaches_spec _ _ _).mpr a')
  have v : g.idxOf (1,7) < g.idxOf (3,1) := by
    apply Nat.lt_of_not_ge
    intro hv
    have b' := sub 4 7 (walk3 (b:=3) (c:=1) (p.mem_iff.mpr (by decide)) (by decide)
      (by decide) (by omega) hv)
    exact (show reaches 4 7 es ≠ true by decide +kernel) ((reaches_spec _ _ _).mpr b')
  have cases' : ∀ x ∈ V, ∀ y ∈ V, reaches x y es = true → x = y ∨ (x,y) ∈ es ∨
      (x,y) ∈ ([(6,2),(0,4),(6,1),(7,3),(3,0),(4,5)] : History) := by decide +kernel
  intro x hx y hy xy
  rcases cases' x hx y hy ((reaches_spec _ _ _).mpr xy) with rfl | edge | hid
  · exact pathRefl _ _
  · exact pathOfEdge (p.mem_iff.mpr edge)
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hid
  rcases hid with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact walk2 (b:=4) (p.mem_iff.mpr (by decide)) (by decide) (by omega)
  · exact walk2 (b:=5) (p.mem_iff.mpr (by decide)) (by decide) (by omega)
  · exact walk2 (b:=4) (p.mem_iff.mpr (by decide)) (by decide) (by omega)
  · exact walk2 (b:=0) (p.mem_iff.mpr (by decide)) (by decide) (by omega)
  · exact walk2 (b:=7) (p.mem_iff.mpr (by decide)) (by decide) (by omega)
  · exact walk2 (b:=3) (p.mem_iff.mpr (by decide)) (by decide) (by omega)

theorem scores (p : g.Perm es) (sub : ∀ x y, path x y g → path x y es) :
    exceptions 8 g = [0,1,2,3,4,5] ∧ indirect g (exceptions 8 g) = 3 := by
  have eq (x : Nat) (hx : x ∈ V) (y : Nat) (hy : y ∈ V) :
      reaches x y g = reaches x y es := by
    apply Bool.eq_iff_iff.mpr
    rw [reaches_spec,reaches_spec]
    exact ⟨sub _ _,fixed p sub _ hx _ hy⟩
  have exc : exceptions 8 g = exceptions 8 es := by
    apply List.filter_congr
    intro y hy
    have src : sources 8 g y = sources 8 es y :=
      List.filter_congr (fun x hx => eq x hx y hy)
    simp only [regular,src]
    have has (x : Nat) : g.contains (x,y) = es.contains (x,y) := by
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem,List.contains_iff_mem]
      exact p.mem_iff
    simp only [has]
  obtain ⟨_,_,_,_,_,_,exc0,hid,_⟩ := properties
  refine ⟨exc.trans exc0,?_⟩
  rw [exc,← hid]
  unfold indirect
  congr 1
  apply List.map_congr_left
  intro i hi
  unfold unseen
  congr 1
  apply List.filter_congr
  intro x hx
  have hx' : x ∈ exceptions 8 es := List.erase_subset hx
  simp only [eq x (List.mem_filter.mp hx').1 i (List.mem_filter.mp hi).1,p.mem_iff]

end RA.StrictExample
