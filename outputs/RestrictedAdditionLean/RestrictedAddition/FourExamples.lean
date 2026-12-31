import RestrictedAddition.SparseRows

namespace RA.FourExamples
open Grouped

/-- The same instance size, cap, exception set and greedy value throughout.
Every example is legal even for integer addition from ten ones. -/
structure Tight (es : History) (h : Nat) : Prop where
  legal : Legal (List.range 10) 5 (fun _ => 1) es
  rows : RowBound 10 5 es
  exc : exceptions 10 es = [0,1,2,3]
  size : (exceptions 10 es).length = 4
  hidden : indirect es (exceptions 10 es) = h
  strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent es x y
  length : es.length = 30
  tight : es.length = unitBound 10 5
  greedy_eq : es.length = greedy 10 5 (fun _ => 1)

private theorem static_of_path {es walk : History} {x y : Nat}
    (sub : walk ⊆ es) (p : path x y walk) : Back es y x := by
  induction walk generalizing x with
  | nil =>
    change x = y at p
    subst x
    exact .here
  | cons e walk ih =>
    obtain ⟨he,hsub⟩ := List.cons_subset.mp sub
    rcases p with p | ⟨rfl,p⟩
    · exact ih hsub p
    · exact .prev he (ih hsub p)

/-- Check an outward tree in parent-first order and an inward tree in
child-first order. These orders certify static reachability only. -/
private theorem certify {es : History} {h : Nat} (out inn : History)
    (hi : inside (List.range 10) es) (hf : fresh es) (hs : safe 5 (fun _ => 1) es)
    (rows : checkRows 10 5 es = true) (exc : exceptions 10 es = [0,1,2,3])
    (hid : indirect es [0,1,2,3] = h) (len : es.length = 30)
    (sub : ∀ e ∈ out ++ inn, e ∈ es)
    (spans : ∀ i ∈ List.range 10, reaches 0 i out = true ∧ reaches i 0 inn = true) :
    Tight es h := by
  have fo : out ⊆ es := fun _ e => sub _ (List.mem_append_left _ e)
  have bi : inn ⊆ es := fun _ e => sub _ (List.mem_append_right _ e)
  have hub (i : Nat) (hi : i ∈ List.range 10) : SameComponent es 0 i :=
    ⟨static_of_path fo ((reaches_spec _ _ _).mp (spans i hi).1),
     static_of_path bi ((reaches_spec _ _ _).mp (spans i hi).2)⟩
  have eq : es.length = unitBound 10 5 := len.trans (by decide)
  refine ⟨⟨hi,hf,hs⟩,(checkRows_spec hi).mp rows,exc,by rw [exc]; rfl,
    by rw [exc]; exact hid,?_,len,eq,eq.trans (greedy_const_one 10 5).symm⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := hub x hx
  obtain ⟨oy,yo⟩ := hub y hy
  exact ⟨oy.trans xo,ox.trans yo⟩


def history0 : History :=
  [(7,8),(2,7),(5,7),(6,5),(3,5),(4,7),(4,5),(9,4),(2,4),(9,6),
   (3,4),(1,9),(0,9),(3,9),(2,6),(3,0),(1,7),(2,5),(1,0),(2,9),
   (1,2),(8,2),(1,4),(1,6),(8,0),(3,2),(8,1),(3,8),(3,6),(1,3)]

theorem tight0 : Tight history0 0 := by
  apply certify
    [(0,9),(9,4),(9,6),(4,7),(4,5),(7,8),(8,2),(8,1),(1,3)]
    [(9,4),(6,5),(4,7),(5,7),(2,7),(7,8),(8,0),(1,0),(3,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history0,safe]
    decide +kernel
  all_goals decide +kernel

def history1 : History :=
  [(7,8),(1,7),(5,7),(6,5),(4,7),(9,7),(4,5),(2,4),(3,6),(9,4),
   (9,6),(3,4),(0,9),(1,9),(2,6),(2,9),(3,5),(1,0),(2,5),(3,0),
   (1,6),(1,4),(2,1),(8,2),(8,0),(8,1),(3,8),(3,2),(3,9),(1,3)]

theorem tight1 : Tight history1 1 := by
  apply certify
    [(0,9),(9,7),(9,4),(9,6),(7,8),(4,5),(8,2),(8,1),(1,3)]
    [(6,5),(9,7),(4,7),(5,7),(7,8),(2,1),(8,0),(3,0),(1,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history1,safe]
    decide +kernel
  all_goals decide +kernel

def history2 : History :=
  [(6,7),(8,6),(1,6),(9,6),(5,7),(1,8),(2,6),(1,7),(4,9),(5,8),
   (4,8),(2,8),(5,4),(1,5),(0,5),(2,1),(0,4),(3,0),(2,4),(9,0),
   (9,1),(3,1),(2,5),(3,4),(3,5),(2,9),(3,9),(7,3),(2,7),(0,2)]

theorem tight2 : Tight history2 2 := by
  apply certify
    [(0,5),(0,4),(0,2),(5,7),(5,8),(4,9),(2,6),(2,1),(7,3)]
    [(8,6),(1,7),(5,7),(6,7),(2,9),(4,9),(7,3),(9,0),(3,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history2,safe]
    decide +kernel
  all_goals decide +kernel

def history3 : History :=
  [(7,2),(9,7),(4,2),(0,9),(5,4),(6,9),(8,4),(1,9),(6,5),(8,7),
   (3,7),(1,4),(6,8),(6,4),(1,5),(0,6),(3,6),(0,8),(0,7),(3,9),
   (3,8),(1,8),(0,5),(0,1),(3,5),(2,0),(1,2),(3,0),(1,3),(6,1)]

theorem tight3 : Tight history3 3 := by
  apply certify
    [(0,9),(0,6),(0,8),(0,7),(0,5),(0,1),(6,4),(7,2),(1,3)]
    [(6,4),(5,4),(8,7),(9,7),(1,2),(4,2),(7,2),(3,0),(2,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history3,safe]
    decide +kernel
  all_goals decide +kernel

def history4 : History :=
  [(4,6),(8,4),(9,8),(2,6),(3,4),(5,9),(2,9),(7,5),(0,7),(1,7),
   (3,5),(3,7),(0,4),(1,5),(0,9),(2,7),(0,5),(1,9),(3,6),(3,2),
   (8,2),(1,3),(0,3),(1,4),(8,3),(1,2),(0,8),(6,0),(1,8),(6,1)]

theorem tight4 : Tight history4 4 := by
  apply certify
    [(0,7),(0,4),(0,9),(0,5),(0,3),(0,8),(4,6),(3,2),(6,1)]
    [(7,5),(5,9),(9,8),(1,4),(8,4),(3,6),(2,6),(4,6),(6,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history4,safe]
    decide +kernel
  all_goals decide +kernel

def history5 : History :=
  [(6,4),(9,6),(1,4),(5,9),(3,4),(8,7),(3,9),(3,8),(3,5),(1,9),
   (7,3),(1,5),(2,3),(0,5),(2,6),(0,6),(2,7),(0,9),(1,7),(1,6),
   (0,1),(2,1),(8,1),(2,5),(2,8),(0,3),(4,2),(0,7),(0,8),(4,0)]

theorem tight5 : Tight history5 5 := by
  apply certify
    [(0,5),(0,6),(0,9),(0,1),(0,3),(0,7),(0,8),(6,4),(4,2)]
    [(5,9),(7,3),(8,1),(2,6),(9,6),(3,4),(1,4),(6,4),(4,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history5,safe]
    decide +kernel
  all_goals decide +kernel

def history6 : History :=
  [(9,8),(3,4),(6,9),(2,8),(6,7),(2,9),(2,7),(6,5),(2,4),(3,9),
   (2,6),(1,6),(0,8),(0,2),(0,4),(5,2),(3,6),(0,5),(0,6),(7,0),
   (3,5),(1,7),(3,7),(1,5),(1,9),(8,3),(1,8),(1,0),(1,2),(4,1)]

theorem tight6 : Tight history6 6 := by
  apply certify
    [(0,8),(0,2),(0,4),(0,5),(0,6),(8,3),(2,9),(2,7),(4,1)]
    [(9,8),(8,3),(5,2),(4,1),(3,7),(2,7),(6,7),(1,0),(7,0)]
  · unfold inside
    decide +kernel
  · unfold fresh
    decide +kernel
  · simp only [history6,safe]
    decide +kernel
  all_goals decide +kernel

/-- Every value up to and including six indirect-only pairs occurs. -/
theorem all_counts {h : Nat} (bound : h ≤ 6) : ∃ es, Tight es h := by
  have cases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,tight0⟩
  · exact ⟨_,tight1⟩
  · exact ⟨_,tight2⟩
  · exact ⟨_,tight3⟩
  · exact ⟨_,tight4⟩
  · exact ⟨_,tight5⟩
  · exact ⟨_,tight6⟩

end RA.FourExamples
