import RestrictedAddition.StrictOrder

namespace RA.StrictExample
open Pair Grouped

variable {a b c d : Nat} {g : History}

private theorem route2 (bc : (b,c) ∈ g) (ne : a ≠ b)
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

private theorem route3 (cd : (c,d) ∈ g) (ne : a ≠ b) (nd : b ≠ c)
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
      exact .inr ⟨rfl,route2 (a:=b) nxt nd (by omega)⟩
    · simp only [ite_eq_right eq,ite_eq_right n] at u
      exact .inl (ih nxt (by omega) (by omega))


/-- A row cannot contain five distinct labels. -/
private theorem clash (w : RowBound 8 4 g) (y : Nat) (X : List Nat)
    (chk : y < 8 ∧ X.Nodup ∧ 4 < X.length)
    (reach : ∀ x ∈ X, path x y g) : False := by
  obtain ⟨S,h,len⟩ := w y chk.1
  have sub : X ⊆ S := fun _ hi => h _ (reach _ hi)
  exact (Nat.not_le.mpr chk.2.2) (Nat.le_trans (chk.2.1.length_le_of_subset sub) len)

private theorem full (p : g.Perm es) (w : RowBound 8 4 g) (x y : Nat)
    (chk : y < 8 ∧ (x :: y :: senders y es).Nodup ∧ 4 < (x :: y :: senders y es).length)
    (h : path x y g) : False := by
  apply clash w _ _ chk
  intro i hi
  rcases List.mem_cons.mp hi with rfl | m
  · exact h
  rcases List.mem_cons.mp m with rfl | m
  · exact pathRefl _ _
  exact pathOfEdge (p.mem_iff.mpr (mem_senders.mp m))

private theorem conflict (p : g.Perm es) (w : RowBound 8 4 g) (x z y : Nat)
    (chk : y < 8 ∧ (x :: z :: y :: senders y es).Nodup ∧
      4 < (x :: z :: y :: senders y es).length)
    (h : path x y g) (k : path z y g) : False := by
  apply clash w _ _ chk
  intro i hi
  rcases List.mem_cons.mp hi with rfl | m
  · exact h
  rcases List.mem_cons.mp m with rfl | m
  · exact k
  rcases List.mem_cons.mp m with rfl | m
  · exact pathRefl _ _
  exact pathOfEdge (p.mem_iff.mpr (mem_senders.mp m))

set_option maxHeartbeats 2000000 in
private theorem force62 (p : g.Perm es) (w : RowBound 8 4 g) : path 6 2 g := by
  apply Classical.byContradiction
  intro miss
  have h6412641 : g.idxOf (6,4) ≤ g.idxOf (4,1) → g.idxOf (2,6) ≤ g.idxOf (6,4) → g.idxOf (6,4) ≤ g.idxOf (4,1) → False :=
    fun u0 u1 u2 => conflict p w 6 2 1 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=2) (b:=6) (c:=4) (d:=1) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h164264 : g.idxOf (1,6) ≤ g.idxOf (6,4) → g.idxOf (2,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 1 2 4 (by decide +kernel)
      (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=2) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h416 : g.idxOf (4,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h426 : g.idxOf (4,2) ≤ g.idxOf (2,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h642 : g.idxOf (6,4) ≤ g.idxOf (4,2) → False :=
    fun u0 => miss
      (route2 (a:=6) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h6412 : g.idxOf (6,4) ≤ g.idxOf (4,1) → g.idxOf (4,1) ≤ g.idxOf (1,2) → False :=
    fun u0 u1 => miss
      (route3 (a:=6) (b:=4) (c:=1) (d:=2) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  clear p w miss
  grind only

set_option maxHeartbeats 2000000 in
private theorem force30 (p : g.Perm es) (w : RowBound 8 4 g) : path 3 0 g := by
  apply Classical.byContradiction
  intro miss
  have h6415641 : g.idxOf (6,4) ≤ g.idxOf (4,1) → g.idxOf (5,6) ≤ g.idxOf (6,4) → g.idxOf (6,4) ≤ g.idxOf (4,1) → False :=
    fun u0 u1 u2 => conflict p w 6 5 1 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=5) (b:=6) (c:=4) (d:=1) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h543703 : g.idxOf (5,4) ≤ g.idxOf (4,3) → g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 u1 => conflict p w 5 7 3 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h643703 : g.idxOf (6,4) ≤ g.idxOf (4,3) → g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 u1 => conflict p w 6 7 3 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h054164 : g.idxOf (0,5) ≤ g.idxOf (5,4) → g.idxOf (1,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 0 1 4 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h0547054 : g.idxOf (0,5) ≤ g.idxOf (5,4) → g.idxOf (7,0) ≤ g.idxOf (0,5) → g.idxOf (0,5) ≤ g.idxOf (5,4) → False :=
    fun u0 u1 u2 => conflict p w 0 7 4 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=7) (b:=0) (c:=5) (d:=4) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h405705 : g.idxOf (4,0) ≤ g.idxOf (0,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h435705 : g.idxOf (4,3) ≤ g.idxOf (3,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h056 : g.idxOf (0,5) ≤ g.idxOf (5,6) → False :=
    fun u0 => full p w 0 6 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h416 : g.idxOf (4,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h037 : g.idxOf (0,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 0 7 (by decide +kernel)
      (route2 (a:=0) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h437 : g.idxOf (4,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h370 : g.idxOf (3,7) ≤ g.idxOf (7,0) → False :=
    fun u0 => miss
      (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h3170 : g.idxOf (3,1) ≤ g.idxOf (1,7) → g.idxOf (1,7) ≤ g.idxOf (7,0) → False :=
    fun u0 u1 => miss
      (route3 (a:=3) (b:=1) (c:=7) (d:=0) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  have h3540 : g.idxOf (3,5) ≤ g.idxOf (5,4) → g.idxOf (5,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 => miss
      (route3 (a:=3) (b:=5) (c:=4) (d:=0) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  clear p w miss
  grind only

set_option maxHeartbeats 2000000 in
private theorem force45 (p : g.Perm es) (w : RowBound 8 4 g) : path 4 5 g := by
  apply Classical.byContradiction
  intro miss
  have h370640 : g.idxOf (3,7) ≤ g.idxOf (7,0) → g.idxOf (6,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 => conflict p w 3 6 0 (by decide +kernel)
      (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h5403540 : g.idxOf (5,4) ≤ g.idxOf (4,0) → g.idxOf (3,5) ≤ g.idxOf (5,4) → g.idxOf (5,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 u2 => conflict p w 5 3 0 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=3) (b:=5) (c:=4) (d:=0) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h6415641 : g.idxOf (6,4) ≤ g.idxOf (4,1) → g.idxOf (5,6) ≤ g.idxOf (6,4) → g.idxOf (6,4) ≤ g.idxOf (4,1) → False :=
    fun u0 u1 u2 => conflict p w 6 5 1 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=5) (b:=6) (c:=4) (d:=1) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h6425642 : g.idxOf (6,4) ≤ g.idxOf (4,2) → g.idxOf (5,6) ≤ g.idxOf (6,4) → g.idxOf (6,4) ≤ g.idxOf (4,2) → False :=
    fun u0 u1 u2 => conflict p w 6 5 2 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=5) (b:=6) (c:=4) (d:=2) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h543703 : g.idxOf (5,4) ≤ g.idxOf (4,3) → g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 u1 => conflict p w 5 7 3 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h643703 : g.idxOf (6,4) ≤ g.idxOf (4,3) → g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 u1 => conflict p w 6 7 3 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h0547054 : g.idxOf (0,5) ≤ g.idxOf (5,4) → g.idxOf (7,0) ≤ g.idxOf (0,5) → g.idxOf (0,5) ≤ g.idxOf (5,4) → False :=
    fun u0 u1 u2 => conflict p w 0 7 4 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=7) (b:=0) (c:=5) (d:=4) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h164264 : g.idxOf (1,6) ≤ g.idxOf (6,4) → g.idxOf (2,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 1 2 4 (by decide +kernel)
      (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=2) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h056 : g.idxOf (0,5) ≤ g.idxOf (5,6) → False :=
    fun u0 => full p w 0 6 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h416 : g.idxOf (4,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h426 : g.idxOf (4,2) ≤ g.idxOf (2,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h037 : g.idxOf (0,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 0 7 (by decide +kernel)
      (route2 (a:=0) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h437 : g.idxOf (4,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h405 : g.idxOf (4,0) ≤ g.idxOf (0,5) → False :=
    fun u0 => miss
      (route2 (a:=4) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h435 : g.idxOf (4,3) ≤ g.idxOf (3,5) → False :=
    fun u0 => miss
      (route2 (a:=4) (b:=3) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h4035 : g.idxOf (4,0) ≤ g.idxOf (0,3) → g.idxOf (0,3) ≤ g.idxOf (3,5) → False :=
    fun u0 u1 => miss
      (route3 (a:=4) (b:=0) (c:=3) (d:=5) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  clear p w miss
  grind only

set_option maxHeartbeats 2000000 in
private theorem force61 (p : g.Perm es) (w : RowBound 8 4 g) : path 6 1 g := by
  apply Classical.byContradiction
  intro miss
  have h270370 : g.idxOf (2,7) ≤ g.idxOf (7,0) → g.idxOf (3,7) ≤ g.idxOf (7,0) → False :=
    fun u0 u1 => conflict p w 2 3 0 (by decide +kernel)
      (route2 (a:=2) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h370540 : g.idxOf (3,7) ≤ g.idxOf (7,0) → g.idxOf (5,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 => conflict p w 3 5 0 (by decide +kernel)
      (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=5) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h5403540 : g.idxOf (5,4) ≤ g.idxOf (4,0) → g.idxOf (3,5) ≤ g.idxOf (5,4) → g.idxOf (5,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 u2 => conflict p w 5 3 0 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=3) (b:=5) (c:=4) (d:=0) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h542642 : g.idxOf (5,4) ≤ g.idxOf (4,2) → g.idxOf (6,4) ≤ g.idxOf (4,2) → False :=
    fun u0 u1 => conflict p w 5 6 2 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h643703 : g.idxOf (6,4) ≤ g.idxOf (4,3) → g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 u1 => conflict p w 6 7 3 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h054164 : g.idxOf (0,5) ≤ g.idxOf (5,4) → g.idxOf (1,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 0 1 4 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h164264 : g.idxOf (1,6) ≤ g.idxOf (6,4) → g.idxOf (2,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 1 2 4 (by decide +kernel)
      (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=2) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h405705 : g.idxOf (4,0) ≤ g.idxOf (0,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h435705 : g.idxOf (4,3) ≤ g.idxOf (3,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h416 : g.idxOf (4,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h426 : g.idxOf (4,2) ≤ g.idxOf (2,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h037 : g.idxOf (0,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 0 7 (by decide +kernel)
      (route2 (a:=0) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h427 : g.idxOf (4,2) ≤ g.idxOf (2,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h437 : g.idxOf (4,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h641 : g.idxOf (6,4) ≤ g.idxOf (4,1) → False :=
    fun u0 => miss
      (route2 (a:=6) (b:=4) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h6431 : g.idxOf (6,4) ≤ g.idxOf (4,3) → g.idxOf (4,3) ≤ g.idxOf (3,1) → False :=
    fun u0 u1 => miss
      (route3 (a:=6) (b:=4) (c:=3) (d:=1) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  clear p w miss
  grind only

set_option maxHeartbeats 2000000 in
private theorem force04 (p : g.Perm es) (w : RowBound 8 4 g) : path 0 4 g := by
  apply Classical.byContradiction
  intro miss
  have h270370 : g.idxOf (2,7) ≤ g.idxOf (7,0) → g.idxOf (3,7) ≤ g.idxOf (7,0) → False :=
    fun u0 u1 => conflict p w 2 3 0 (by decide +kernel)
      (route2 (a:=2) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h370540 : g.idxOf (3,7) ≤ g.idxOf (7,0) → g.idxOf (5,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 => conflict p w 3 5 0 (by decide +kernel)
      (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=5) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h5403540 : g.idxOf (5,4) ≤ g.idxOf (4,0) → g.idxOf (3,5) ≤ g.idxOf (5,4) → g.idxOf (5,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 u2 => conflict p w 5 3 0 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=3) (b:=5) (c:=4) (d:=0) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h6412641 : g.idxOf (6,4) ≤ g.idxOf (4,1) → g.idxOf (2,6) ≤ g.idxOf (6,4) → g.idxOf (6,4) ≤ g.idxOf (4,1) → False :=
    fun u0 u1 u2 => conflict p w 6 2 1 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=2) (b:=6) (c:=4) (d:=1) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h542642 : g.idxOf (5,4) ≤ g.idxOf (4,2) → g.idxOf (6,4) ≤ g.idxOf (4,2) → False :=
    fun u0 u1 => conflict p w 5 6 2 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h643703 : g.idxOf (6,4) ≤ g.idxOf (4,3) → g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 u1 => conflict p w 6 7 3 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h164264 : g.idxOf (1,6) ≤ g.idxOf (6,4) → g.idxOf (2,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 1 2 4 (by decide +kernel)
      (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=2) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h405705 : g.idxOf (4,0) ≤ g.idxOf (0,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h435705 : g.idxOf (4,3) ≤ g.idxOf (3,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h416 : g.idxOf (4,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h426 : g.idxOf (4,2) ≤ g.idxOf (2,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h037 : g.idxOf (0,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 0 7 (by decide +kernel)
      (route2 (a:=0) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h427 : g.idxOf (4,2) ≤ g.idxOf (2,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h437 : g.idxOf (4,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h054 : g.idxOf (0,5) ≤ g.idxOf (5,4) → False :=
    fun u0 => miss
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h0354 : g.idxOf (0,3) ≤ g.idxOf (3,5) → g.idxOf (3,5) ≤ g.idxOf (5,4) → False :=
    fun u0 u1 => miss
      (route3 (a:=0) (b:=3) (c:=5) (d:=4) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  have h0564 : g.idxOf (0,5) ≤ g.idxOf (5,6) → g.idxOf (5,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => miss
      (route3 (a:=0) (b:=5) (c:=6) (d:=4) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  clear p w miss
  grind only

set_option maxHeartbeats 2000000 in
private theorem force73 (p : g.Perm es) (w : RowBound 8 4 g) : path 7 3 g := by
  apply Classical.byContradiction
  intro miss
  have h170370 : g.idxOf (1,7) ≤ g.idxOf (7,0) → g.idxOf (3,7) ≤ g.idxOf (7,0) → False :=
    fun u0 u1 => conflict p w 1 3 0 (by decide +kernel)
      (route2 (a:=1) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h270370 : g.idxOf (2,7) ≤ g.idxOf (7,0) → g.idxOf (3,7) ≤ g.idxOf (7,0) → False :=
    fun u0 u1 => conflict p w 2 3 0 (by decide +kernel)
      (route2 (a:=2) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h370640 : g.idxOf (3,7) ≤ g.idxOf (7,0) → g.idxOf (6,4) ≤ g.idxOf (4,0) → False :=
    fun u0 u1 => conflict p w 3 6 0 (by decide +kernel)
      (route2 (a:=3) (b:=7) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=0) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h031641 : g.idxOf (0,3) ≤ g.idxOf (3,1) → g.idxOf (6,4) ≤ g.idxOf (4,1) → False :=
    fun u0 u1 => conflict p w 0 6 1 (by decide +kernel)
      (route2 (a:=0) (b:=3) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=1) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h542642 : g.idxOf (5,4) ≤ g.idxOf (4,2) → g.idxOf (6,4) ≤ g.idxOf (4,2) → False :=
    fun u0 u1 => conflict p w 5 6 2 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h6425642 : g.idxOf (6,4) ≤ g.idxOf (4,2) → g.idxOf (5,6) ≤ g.idxOf (6,4) → g.idxOf (6,4) ≤ g.idxOf (4,2) → False :=
    fun u0 u1 u2 => conflict p w 6 5 2 (by decide +kernel)
      (route2 (a:=6) (b:=4) (c:=2) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=5) (b:=6) (c:=4) (d:=2) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h543643 : g.idxOf (5,4) ≤ g.idxOf (4,3) → g.idxOf (6,4) ≤ g.idxOf (4,3) → False :=
    fun u0 u1 => conflict p w 5 6 3 (by decide +kernel)
      (route2 (a:=5) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=6) (b:=4) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h054164 : g.idxOf (0,5) ≤ g.idxOf (5,4) → g.idxOf (1,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 0 1 4 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h054354 : g.idxOf (0,5) ≤ g.idxOf (5,4) → g.idxOf (3,5) ≤ g.idxOf (5,4) → False :=
    fun u0 u1 => conflict p w 0 3 4 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=3) (b:=5) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h164264 : g.idxOf (1,6) ≤ g.idxOf (6,4) → g.idxOf (2,6) ≤ g.idxOf (6,4) → False :=
    fun u0 u1 => conflict p w 1 2 4 (by decide +kernel)
      (route2 (a:=1) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=2) (b:=6) (c:=4) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h405705 : g.idxOf (4,0) ≤ g.idxOf (0,5) → g.idxOf (7,0) ≤ g.idxOf (0,5) → False :=
    fun u0 u1 => conflict p w 4 7 5 (by decide +kernel)
      (route2 (a:=4) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route2 (a:=7) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u1)
  have h4056435 : g.idxOf (4,0) ≤ g.idxOf (0,5) → g.idxOf (6,4) ≤ g.idxOf (4,3) → g.idxOf (4,3) ≤ g.idxOf (3,5) → False :=
    fun u0 u1 u2 => conflict p w 4 6 5 (by decide +kernel)
      (route2 (a:=4) (b:=0) (c:=5) (p.mem_iff.mpr (by decide)) (by decide) u0) (route3 (a:=6) (b:=4) (c:=3) (d:=5) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u1 u2)
  have h056 : g.idxOf (0,5) ≤ g.idxOf (5,6) → False :=
    fun u0 => full p w 0 6 (by decide +kernel)
      (route2 (a:=0) (b:=5) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h316 : g.idxOf (3,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 3 6 (by decide +kernel)
      (route2 (a:=3) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h416 : g.idxOf (4,1) ≤ g.idxOf (1,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=1) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h426 : g.idxOf (4,2) ≤ g.idxOf (2,6) → False :=
    fun u0 => full p w 4 6 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=6) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h037 : g.idxOf (0,3) ≤ g.idxOf (3,7) → False :=
    fun u0 => full p w 0 7 (by decide +kernel)
      (route2 (a:=0) (b:=3) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h427 : g.idxOf (4,2) ≤ g.idxOf (2,7) → False :=
    fun u0 => full p w 4 7 (by decide +kernel)
      (route2 (a:=4) (b:=2) (c:=7) (p.mem_iff.mpr (by decide)) (by decide) u0)
  have h4317 : g.idxOf (4,3) ≤ g.idxOf (3,1) → g.idxOf (3,1) ≤ g.idxOf (1,7) → False :=
    fun u0 u1 => full p w 4 7 (by decide +kernel)
      (route3 (a:=4) (b:=3) (c:=1) (d:=7) (p.mem_iff.mpr (by decide)) (by decide) (by decide) u0 u1)
  have h703 : g.idxOf (7,0) ≤ g.idxOf (0,3) → False :=
    fun u0 => miss
      (route2 (a:=7) (b:=0) (c:=3) (p.mem_iff.mpr (by decide)) (by decide) u0)
  clear p w miss
  grind only

private theorem remains (p : g.Perm es) (w : RowBound 8 4 g) :
    ∀ x ∈ V, ∀ y ∈ V, path x y es → path x y g := by
  have cases' : ∀ x ∈ V, ∀ y ∈ V, reaches x y es = true → x = y ∨ (x,y) ∈ es ∨
      (x,y) ∈ ([(6,2),(0,4),(6,1),(7,3),(3,0),(4,5)] : History) := by decide +kernel
  intro x hx y hy xy
  rcases cases' x hx y hy ((reaches_spec _ _ _).mpr xy) with rfl | edge | hid
  · exact pathRefl _ _
  · exact pathOfEdge (p.mem_iff.mpr edge)
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hid
  rcases hid with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact force62 p w
  · exact force04 p w
  · exact force61 p w
  · exact force73 p w
  · exact force30 p w
  · exact force45 p w

private theorem outside (ins : inside V g) {y : Nat} (ny : y ∉ V) :
    ∀ x, path x y g → x = y := by
  induction g with
  | nil => exact fun _ h => h
  | cons e g ih =>
    have rec' := ih (fun f hf => ins f (List.mem_cons_of_mem _ hf))
    intro x h
    rcases h with old | ⟨_,k⟩
    · exact rec' x old
    · exact (ny ((rec' _ k) ▸ (ins _ List.mem_cons_self).2.1)).elim

/-- The four-label bound alone fixes all reachability sets under reordering. -/
theorem fixed_cap (p : g.Perm es) (w : RowBound 8 4 g) :
    ∀ x y, path x y g ↔ path x y es := by
  intro x y
  have hi : inside V es := properties.1
  have gi : inside V g := fun e h => hi e (p.subset h)
  by_cases hy : y ∈ V
  · refine ⟨?_,fun h => remains p w x (source_mem hi hy h) y hy h⟩
    intro h
    have yy : y < 8 := List.mem_range.mp hy
    apply (sources_spec hi yy).mp
    apply Classical.byContradiction
    intro bad
    have nd : (sources 8 es y).Nodup := List.nodup_range.filter _
    have sz : (sources 8 es y).length = 4 := properties.2.2.2.2.1 y hy
    apply clash w y (x :: sources 8 es y) ⟨yy,List.nodup_cons.mpr ⟨bad,nd⟩,by simp [sz]⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · exact h
    · exact remains p w j (List.mem_filter.mp m).1 y hy ((sources_spec hi yy).mp m)
  · exact ⟨fun h => (outside gi hy x h).symm ▸ pathRefl y es,
           fun h => (outside hi hy x h).symm ▸ pathRefl y g⟩

theorem scores_cap (p : g.Perm es) (w : RowBound 8 4 g) :
    exceptions 8 g = [0,1,2,3,4,5] ∧ indirect g (exceptions 8 g) = 3 :=
  scores p (fun x y => (fixed_cap p w x y).mp)

end RA.StrictExample
