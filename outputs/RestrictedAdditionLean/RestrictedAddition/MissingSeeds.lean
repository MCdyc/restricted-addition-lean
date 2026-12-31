import RestrictedAddition.Threshold
import RestrictedAddition.Components

/- Ten tight examples generated from the missing-pair search. -/

namespace RA.MissingHunt

def once (x y : Nat) : History → Bool
  | [] => false
  | e :: es => once x y es || (decide (x = e.1) && reaches e.2 y es)

def twice (x y : Nat) : History → Bool
  | [] => false
  | e :: es => twice x y es || (decide (x = e.1) && once e.2 y es)

def hasLongR (es : History) :=
  (List.range 3).any (fun x => (List.range 3).any (fun y => twice x y es))

def NoLongR (es : History) : Prop :=
  ∀ x y i j : Nat, x < 3 → y < 3 → ∀ l m s : History,
    es = l ++ (x,i) :: (m ++ (i,j) :: s) → ¬path j y s

theorem noLongR_of_false {es : History} (he : hasLongR es = false) : NoLongR es := by
  intro x y i j hx hy l m s h hp
  subst es
  have h1 : once i y (m ++ (i,j) :: s) = true := by
    clear he
    induction m with
    | nil => simp [once, reaches_spec, hp]
    | cons e ms ih => simp [once, ih]
  have h2 : twice x y (l ++ (x,i) :: (m ++ (i,j) :: s)) = true := by
    clear he
    induction l with
    | nil => simp [twice, h1]
    | cons e ls ih => simp [twice, ih]
  have yes : hasLongR (l ++ (x,i) :: (m ++ (i,j) :: s)) = true :=
    List.any_eq_true.mpr ⟨x,List.mem_range.mpr hx,
      List.any_eq_true.mpr ⟨y,List.mem_range.mpr hy,h2⟩⟩
  exact Bool.false_ne_true (he.symm.trans yes)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000


namespace NoneSeed

def g : History :=
  [(3, 9), (3, 4), (3, 8), (7, 8), (3, 5), (3, 6), (3, 7), (0, 3), (5, 0), (2, 3), (7, 0), (6, 7), (5, 7), (1, 6), (5, 6), (1, 3), (9, 1), (5, 1), (2, 5), (4, 9), (2, 9), (8, 2), (4, 5), (4, 8)]

theorem strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent g x y := by
  have center : ∀ x ∈ List.range 10, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.here))),
             .prev (show (1, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 8) ∈ g by decide) (.prev (show (8, 2) ∈ g by decide) (.here))),
             .prev (show (2, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 4) ∈ g by decide) (.here)),
             .prev (show (4, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 5) ∈ g by decide) (.here)),
             .prev (show (5, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 6) ∈ g by decide) (.here)),
             .prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 7) ∈ g by decide) (.here)),
             .prev (show (7, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 8) ∈ g by decide) (.here)),
             .prev (show (8, 2) ∈ g by decide) (.prev (show (2, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.here)),
             .prev (show (9, 1) ∈ g by decide) (.prev (show (1, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 10) g ∧ fresh g ∧
    exceptions 10 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [] ∧
    (List.range 10).map (width (List.range 10) g) = [4, 4, 4, 4, 2, 4, 4, 4, 4, 4] ∧
    rowOverflow (List.range 10) g 4 = 0 ∧
    g.length = 24 ∧
    g.length = unitBound 10 4 + rowOverflow (List.range 10) g 4 ∧
    low (List.range 10) g 3 + 2 ≤ 4 ∧ 4 ≤ low (List.range 10) g 4 ∧
    RowBound 10 4 g ∧ NoLongR g := by
  have hi : inside (List.range 10) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end NoneSeed

namespace OneSeed

def g : History :=
  [(3, 9), (5, 7), (8, 9), (1, 6), (6, 8), (1, 4), (1, 8), (3, 8), (3, 5), (4, 6), (0, 4), (1, 3), (1, 5), (7, 1), (3, 6), (2, 7), (0, 1), (0, 7), (3, 4), (0, 5), (0, 3), (2, 3), (9, 2), (9, 0)]

theorem strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent g x y := by
  have center : ∀ x ∈ List.range 10, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.here),
             .prev (show (1, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 2) ∈ g by decide) (.here))),
             .prev (show (2, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 6) ∈ g by decide) (.prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.here),
             .prev (show (5, 7) ∈ g by decide) (.prev (show (7, 1) ∈ g by decide) (.prev (show (1, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.prev (show (4, 6) ∈ g by decide) (.here)),
             .prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 7) ∈ g by decide) (.here),
             .prev (show (7, 1) ∈ g by decide) (.prev (show (1, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.prev (show (1, 8) ∈ g by decide) (.here)),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.here)),
             .prev (show (9, 0) ∈ g by decide) (.here)⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 10) g ∧ fresh g ∧
    exceptions 10 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(0, 1)] ∧
    (List.range 10).map (width (List.range 10) g) = [4, 4, 4, 4, 4, 4, 4, 4, 4, 3] ∧
    rowOverflow (List.range 10) g 4 = 0 ∧
    g.length = 24 ∧
    g.length = unitBound 10 4 + rowOverflow (List.range 10) g 4 ∧
    low (List.range 10) g 3 + 2 ≤ 4 ∧ 4 ≤ low (List.range 10) g 4 ∧
    RowBound 10 4 g ∧ NoLongR g := by
  have hi : inside (List.range 10) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end OneSeed

namespace ForkSeed

def g : History :=
  [(6, 9), (3, 6), (0, 1), (8, 9), (5, 6), (7, 8), (5, 7), (2, 6), (0, 6), (3, 2), (4, 8), (4, 9), (4, 5), (2, 4), (1, 4), (5, 1), (2, 5), (7, 2), (0, 8), (3, 1), (0, 7), (0, 3), (3, 8), (3, 7), (3, 4), (0, 2), (0, 5), (0, 4), (3, 5), (9, 0)]

theorem strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent g x y := by
  have center : ∀ x ∈ List.range 10, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.here),
             .prev (show (1, 4) ∈ g by decide) (.prev (show (4, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 2) ∈ g by decide) (.here),
             .prev (show (2, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.here),
             .prev (show (5, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.here),
             .prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 7) ∈ g by decide) (.here),
             .prev (show (7, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 8) ∈ g by decide) (.here),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.here)),
             .prev (show (9, 0) ∈ g by decide) (.here)⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 10) g ∧ fresh g ∧
    exceptions 10 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(0, 1), (0, 2)] ∧
    (List.range 10).map (width (List.range 10) g) = [5, 5, 5, 2, 5, 5, 5, 4, 5, 4] ∧
    rowOverflow (List.range 10) g 5 = 0 ∧
    g.length = 30 ∧
    g.length = unitBound 10 5 + rowOverflow (List.range 10) g 5 ∧
    low (List.range 10) g 4 + 2 ≤ 5 ∧ 5 ≤ low (List.range 10) g 5 ∧
    RowBound 10 5 g ∧ NoLongR g := by
  have hi : inside (List.range 10) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end ForkSeed

namespace JoinSeed

def g : History :=
  [(5, 9), (2, 5), (8, 9), (3, 6), (3, 5), (7, 8), (3, 1), (1, 7), (3, 9), (2, 4), (2, 7), (3, 8), (3, 7), (6, 8), (4, 7), (1, 6), (0, 6), (2, 0), (1, 4), (2, 8), (2, 6), (4, 5), (2, 3), (0, 3), (1, 0), (1, 5), (0, 4), (3, 4), (9, 1), (9, 2)]

theorem strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent g x y := by
  have center : ∀ x ∈ List.range 10, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 1) ∈ g by decide) (.here)),
             .prev (show (1, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 2) ∈ g by decide) (.here))),
             .prev (show (2, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 5) ∈ g by decide) (.prev (show (5, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 5) ∈ g by decide) (.here)),
             .prev (show (5, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.here),
             .prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 7) ∈ g by decide) (.here)),
             .prev (show (7, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.prev (show (6, 8) ∈ g by decide) (.here)),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.here)),
             .prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 10) g ∧ fresh g ∧
    exceptions 10 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(2, 0), (1, 0)] ∧
    (List.range 10).map (width (List.range 10) g) = [4, 5, 5, 3, 5, 5, 5, 5, 5, 4] ∧
    rowOverflow (List.range 10) g 5 = 0 ∧
    g.length = 30 ∧
    g.length = unitBound 10 5 + rowOverflow (List.range 10) g 5 ∧
    low (List.range 10) g 4 + 2 ≤ 5 ∧ 5 ≤ low (List.range 10) g 5 ∧
    RowBound 10 5 g ∧ NoLongR g := by
  have hi : inside (List.range 10) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end JoinSeed

namespace ChainSeed

def g : History :=
  [(6, 7), (8, 9), (2, 4), (3, 7), (6, 8), (5, 9), (5, 6), (0, 5), (1, 5), (4, 5), (2, 6), (2, 5), (3, 8), (0, 3), (0, 6), (2, 8), (1, 4), (7, 8), (0, 4), (2, 3), (7, 0), (2, 7), (1, 7), (3, 4), (1, 6), (9, 2), (1, 2), (1, 3), (1, 9), (0, 1)]

theorem strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent g x y := by
  have center : ∀ x ∈ List.range 10, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.here),
             .prev (show (1, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.prev (show (1, 2) ∈ g by decide) (.here)),
             .prev (show (2, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 5) ∈ g by decide) (.prev (show (5, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.here),
             .prev (show (5, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.here),
             .prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 7) ∈ g by decide) (.here)),
             .prev (show (7, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 8) ∈ g by decide) (.here)),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 2) ∈ g by decide) (.prev (show (2, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.prev (show (5, 9) ∈ g by decide) (.here)),
             .prev (show (9, 2) ∈ g by decide) (.prev (show (2, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 10) g ∧ fresh g ∧
    exceptions 10 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(1, 2), (0, 1)] ∧
    (List.range 10).map (width (List.range 10) g) = [4, 5, 5, 4, 5, 5, 5, 5, 5, 4] ∧
    rowOverflow (List.range 10) g 5 = 0 ∧
    g.length = 30 ∧
    g.length = unitBound 10 5 + rowOverflow (List.range 10) g 5 ∧
    low (List.range 10) g 4 + 2 ≤ 5 ∧ 5 ≤ low (List.range 10) g 5 ∧
    RowBound 10 5 g ∧ NoLongR g := by
  have hi : inside (List.range 10) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end ChainSeed

namespace NonePositive

def g : History :=
  [(3, 9), (3, 4), (3, 8), (7, 8), (3, 5), (3, 6), (3, 7), (10, 3), (1, 10), (2, 10), (0, 10), (0, 3), (5, 0), (2, 3), (7, 0), (6, 7), (5, 7), (1, 6), (5, 6), (1, 3), (9, 1), (5, 1), (2, 5), (4, 9), (2, 9), (8, 2), (4, 5), (4, 8)]

theorem strong : ∀ x ∈ List.range 11, ∀ y ∈ List.range 11, SameComponent g x y := by
  have center : ∀ x ∈ List.range 11, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.here))),
             .prev (show (1, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 8) ∈ g by decide) (.prev (show (8, 2) ∈ g by decide) (.here))),
             .prev (show (2, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 4) ∈ g by decide) (.here)),
             .prev (show (4, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 5) ∈ g by decide) (.here)),
             .prev (show (5, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 6) ∈ g by decide) (.here)),
             .prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 7) ∈ g by decide) (.here)),
             .prev (show (7, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 8) ∈ g by decide) (.here)),
             .prev (show (8, 2) ∈ g by decide) (.prev (show (2, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.here)),
             .prev (show (9, 1) ∈ g by decide) (.prev (show (1, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 10) ∈ g by decide) (.here),
             .prev (show (10, 3) ∈ g by decide) (.prev (show (3, 5) ∈ g by decide) (.prev (show (5, 0) ∈ g by decide) (.here)))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 11) g ∧ fresh g ∧
    exceptions 11 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [] ∧
    (List.range 11).map (width (List.range 11) g) = [4, 4, 4, 5, 2, 4, 4, 4, 4, 4, 4] ∧
    rowOverflow (List.range 11) g 4 = 1 ∧
    g.length = 28 ∧
    g.length = unitBound 11 4 + rowOverflow (List.range 11) g 4 ∧
    low (List.range 11) g 3 + 2 ≤ 4 ∧ 4 ≤ low (List.range 11) g 4 ∧
    RowBound 11 5 g ∧ NoLongR g := by
  have hi : inside (List.range 11) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end NonePositive

namespace OnePositive

def g : History :=
  [(3, 9), (5, 7), (8, 9), (1, 6), (6, 8), (1, 4), (1, 8), (3, 8), (3, 5), (4, 6), (10, 4), (1, 10), (2, 10), (0, 10), (0, 4), (1, 3), (1, 5), (7, 1), (3, 6), (2, 7), (0, 1), (0, 7), (3, 4), (0, 5), (0, 3), (2, 3), (9, 2), (9, 0)]

theorem strong : ∀ x ∈ List.range 11, ∀ y ∈ List.range 11, SameComponent g x y := by
  have center : ∀ x ∈ List.range 11, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.here),
             .prev (show (1, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 2) ∈ g by decide) (.here))),
             .prev (show (2, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 6) ∈ g by decide) (.prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.here),
             .prev (show (5, 7) ∈ g by decide) (.prev (show (7, 1) ∈ g by decide) (.prev (show (1, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.prev (show (4, 6) ∈ g by decide) (.here)),
             .prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 7) ∈ g by decide) (.here),
             .prev (show (7, 1) ∈ g by decide) (.prev (show (1, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.prev (show (1, 8) ∈ g by decide) (.here)),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.here)),
             .prev (show (9, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 10) ∈ g by decide) (.here),
             .prev (show (10, 4) ∈ g by decide) (.prev (show (4, 6) ∈ g by decide) (.prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 11) g ∧ fresh g ∧
    exceptions 11 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(0, 1)] ∧
    (List.range 11).map (width (List.range 11) g) = [4, 4, 4, 4, 5, 4, 4, 4, 4, 3, 4] ∧
    rowOverflow (List.range 11) g 4 = 1 ∧
    g.length = 28 ∧
    g.length = unitBound 11 4 + rowOverflow (List.range 11) g 4 ∧
    low (List.range 11) g 3 + 2 ≤ 4 ∧ 4 ≤ low (List.range 11) g 4 ∧
    RowBound 11 5 g ∧ NoLongR g := by
  have hi : inside (List.range 11) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end OnePositive

namespace ForkPositive

def g : History :=
  [(6, 9), (10, 6), (1, 10), (2, 10), (3, 10), (0, 10), (3, 6), (0, 1), (8, 9), (5, 6), (7, 8), (5, 7), (2, 6), (0, 6), (3, 2), (4, 8), (4, 9), (4, 5), (2, 4), (1, 4), (5, 1), (2, 5), (7, 2), (0, 8), (3, 1), (0, 7), (0, 3), (3, 8), (3, 7), (3, 4), (0, 2), (0, 5), (0, 4), (3, 5), (9, 0)]

theorem strong : ∀ x ∈ List.range 11, ∀ y ∈ List.range 11, SameComponent g x y := by
  have center : ∀ x ∈ List.range 11, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.here),
             .prev (show (1, 4) ∈ g by decide) (.prev (show (4, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 2) ∈ g by decide) (.here),
             .prev (show (2, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.here),
             .prev (show (5, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.here),
             .prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 7) ∈ g by decide) (.here),
             .prev (show (7, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 8) ∈ g by decide) (.here),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.here)),
             .prev (show (9, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 10) ∈ g by decide) (.here),
             .prev (show (10, 6) ∈ g by decide) (.prev (show (6, 9) ∈ g by decide) (.prev (show (9, 0) ∈ g by decide) (.here)))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 11) g ∧ fresh g ∧
    exceptions 11 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(0, 1), (0, 2)] ∧
    (List.range 11).map (width (List.range 11) g) = [5, 5, 5, 2, 5, 5, 6, 4, 5, 4, 5] ∧
    rowOverflow (List.range 11) g 5 = 1 ∧
    g.length = 35 ∧
    g.length = unitBound 11 5 + rowOverflow (List.range 11) g 5 ∧
    low (List.range 11) g 4 + 2 ≤ 5 ∧ 5 ≤ low (List.range 11) g 5 ∧
    RowBound 11 6 g ∧ NoLongR g := by
  have hi : inside (List.range 11) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end ForkPositive

namespace JoinPositive

def g : History :=
  [(5, 9), (10, 5), (0, 10), (1, 10), (2, 10), (4, 10), (2, 5), (8, 9), (3, 6), (3, 5), (7, 8), (3, 1), (1, 7), (3, 9), (2, 4), (2, 7), (3, 8), (3, 7), (6, 8), (4, 7), (1, 6), (0, 6), (2, 0), (1, 4), (2, 8), (2, 6), (4, 5), (2, 3), (0, 3), (1, 0), (1, 5), (0, 4), (3, 4), (9, 1), (9, 2)]

theorem strong : ∀ x ∈ List.range 11, ∀ y ∈ List.range 11, SameComponent g x y := by
  have center : ∀ x ∈ List.range 11, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 1) ∈ g by decide) (.here)),
             .prev (show (1, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.prev (show (9, 2) ∈ g by decide) (.here))),
             .prev (show (2, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 5) ∈ g by decide) (.prev (show (5, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 10) ∈ g by decide) (.prev (show (10, 5) ∈ g by decide) (.here)),
             .prev (show (5, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.here),
             .prev (show (6, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 7) ∈ g by decide) (.here)),
             .prev (show (7, 8) ∈ g by decide) (.prev (show (8, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.prev (show (6, 8) ∈ g by decide) (.here)),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 9) ∈ g by decide) (.here)),
             .prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 10) ∈ g by decide) (.here),
             .prev (show (10, 5) ∈ g by decide) (.prev (show (5, 9) ∈ g by decide) (.prev (show (9, 1) ∈ g by decide) (.prev (show (1, 0) ∈ g by decide) (.here))))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 11) g ∧ fresh g ∧
    exceptions 11 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(2, 0), (1, 0)] ∧
    (List.range 11).map (width (List.range 11) g) = [4, 5, 5, 3, 5, 6, 5, 5, 5, 4, 5] ∧
    rowOverflow (List.range 11) g 5 = 1 ∧
    g.length = 35 ∧
    g.length = unitBound 11 5 + rowOverflow (List.range 11) g 5 ∧
    low (List.range 11) g 4 + 2 ≤ 5 ∧ 5 ≤ low (List.range 11) g 5 ∧
    RowBound 11 6 g ∧ NoLongR g := by
  have hi : inside (List.range 11) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end JoinPositive

namespace ChainPositive

def g : History :=
  [(6, 7), (8, 9), (2, 4), (3, 7), (6, 8), (5, 9), (5, 6), (0, 5), (1, 5), (4, 5), (10, 4), (0, 10), (2, 10), (3, 10), (1, 10), (2, 6), (2, 5), (3, 8), (0, 3), (0, 6), (2, 8), (1, 4), (7, 8), (0, 4), (2, 3), (7, 0), (2, 7), (1, 7), (3, 4), (1, 6), (9, 2), (1, 2), (1, 3), (1, 9), (0, 1)]

theorem strong : ∀ x ∈ List.range 11, ∀ y ∈ List.range 11, SameComponent g x y := by
  have center : ∀ x ∈ List.range 11, SameComponent g 0 x := by
    intro x hx
    change x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.here,
             .here⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.here),
             .prev (show (1, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 1) ∈ g by decide) (.prev (show (1, 2) ∈ g by decide) (.here)),
             .prev (show (2, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.here),
             .prev (show (3, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 4) ∈ g by decide) (.here),
             .prev (show (4, 5) ∈ g by decide) (.prev (show (5, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.here),
             .prev (show (5, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 6) ∈ g by decide) (.here),
             .prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 7) ∈ g by decide) (.here)),
             .prev (show (7, 0) ∈ g by decide) (.here)⟩
    · exact ⟨.prev (show (0, 3) ∈ g by decide) (.prev (show (3, 8) ∈ g by decide) (.here)),
             .prev (show (8, 9) ∈ g by decide) (.prev (show (9, 2) ∈ g by decide) (.prev (show (2, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here))))⟩
    · exact ⟨.prev (show (0, 5) ∈ g by decide) (.prev (show (5, 9) ∈ g by decide) (.here)),
             .prev (show (9, 2) ∈ g by decide) (.prev (show (2, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))⟩
    · exact ⟨.prev (show (0, 10) ∈ g by decide) (.here),
             .prev (show (10, 4) ∈ g by decide) (.prev (show (4, 5) ∈ g by decide) (.prev (show (5, 6) ∈ g by decide) (.prev (show (6, 7) ∈ g by decide) (.prev (show (7, 0) ∈ g by decide) (.here)))))⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := center x hx
  obtain ⟨oy,yo⟩ := center y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem tight :
    inside (List.range 11) g ∧ fresh g ∧
    exceptions 11 g = [0,1,2] ∧
    g.filter (fun e => decide (e.1 < 3 ∧ e.2 < 3)) = [(1, 2), (0, 1)] ∧
    (List.range 11).map (width (List.range 11) g) = [4, 5, 5, 4, 6, 5, 5, 5, 5, 4, 5] ∧
    rowOverflow (List.range 11) g 5 = 1 ∧
    g.length = 35 ∧
    g.length = unitBound 11 5 + rowOverflow (List.range 11) g 5 ∧
    low (List.range 11) g 4 + 2 ≤ 5 ∧ 5 ≤ low (List.range 11) g 5 ∧
    RowBound 11 6 g ∧ NoLongR g := by
  have hi : inside (List.range 11) g := by unfold inside; decide +kernel
  refine ⟨hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,(checkRows_spec hi).mp ?_,noLongR_of_false ?_⟩
  · unfold fresh
    decide +kernel
  all_goals decide +kernel

end ChainPositive

end RA.MissingHunt
