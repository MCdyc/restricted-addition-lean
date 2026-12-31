import RestrictedAddition.BridgeDefs

/-!
The two preliminary phases in the expanded history use only unit senders.
Every original vertex i gains extra i units, and every auxiliary vertex
reaches m. Replaying the given history cannot change any auxiliary vertex.
-/

namespace RA

private theorem run_join (a : State) (xs ys : History) :
    run a (xs ++ ys) = run (run a xs) ys := by
  simp only [run, List.foldl_append]

private theorem unit_block (b : State) (f : Nat → Nat) (t r : Nat)
    (h : ∀ j, j < r → f j ≠ t ∧ b (f j) = 1) (y : Nat) :
    run b ((List.range r).map (fun j => (f j, t))) y =
      if y = t then b y + r else b y := by
  induction r generalizing y with
  | zero => simp [run]
  | succ r ih =>
    have hp := ih (fun j hj => h j (by omega))
    obtain ⟨hne,hb⟩ := h r (by omega)
    rw [List.range_succ, List.map_append, run_join]
    simp only [List.map_cons, List.map_nil]
    change step (run b ((List.range r).map (fun j => (f j,t)))) (f r,t) y = _
    simp only [step, hp, hne, ite_false, ite_true, hb]
    by_cases he : y = t
    · subst y; simp only [ite_true]; omega
    · simp [he]

private theorem boost_prefix (n m K : Nat) (a : State) (p : Nat) (hp : p ≤ n) (y : Nat) :
    run (fun _ => 1) ((List.range p).flatMap fun i =>
      (List.range (extra m K a i)).map fun j => (n+j,i)) y =
      if y < p then 1 + extra m K a y else 1 := by
  induction p generalizing y with
  | zero => simp [run]
  | succ p ih =>
    have hu := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, run_join]
    have h : ∀ j, j < extra m K a p → n + j ≠ p ∧
        run (fun _ => 1) ((List.range p).flatMap fun i =>
          (List.range (extra m K a i)).map fun j => (n+j,i)) (n+j) = 1 := by
      intro j _
      rw [hu]
      exact ⟨by omega, ite_eq_right (by omega)⟩
    rw [unit_block _ (fun j => n+j) p _ h y, hu]
    by_cases he : y = p
    · subst y; simp
    · rw [ite_eq_right he]
      have hiff : y < p + 1 ↔ y < p := by omega
      simp [hiff]

private theorem flood_prefix {n m : Nat} {b : State} (hm : m ≤ n)
    (hb : ∀ i, i < m - 1 → b i = 1) (p : Nat) (y : Nat) :
    run b ((List.range p).flatMap fun j =>
      (List.range (m-1)).map fun i => (i,n+j)) y =
      if n ≤ y ∧ y < n + p then b y + (m-1) else b y := by
  induction p generalizing y with
  | zero =>
    have h : ¬(n ≤ y ∧ y < n + 0) := by omega
    rw [ite_eq_right h]
    rfl
  | succ p ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, run_join]
    have h : ∀ i, i < m - 1 → i ≠ n + p ∧
        run b ((List.range p).flatMap fun j =>
          (List.range (m-1)).map fun i => (i,n+j)) i = 1 := by
      intro i hi
      rw [ih, ite_eq_right (by omega)]
      exact ⟨by omega, hb i hi⟩
    rw [unit_block _ (fun i => i) (n+p) _ h y, ih]
    repeat' split <;> try omega

private theorem replay_inside {n : Nat} {es : History}
    (hi : inside (List.range n) es) (a b : State)
    (he : ∀ y, y < n → a y = b y) (y : Nat) :
    run a es y = if y < n then run b es y else a y := by
  induction es generalizing a b with
  | nil =>
    change a y = if y < n then b y else a y
    split
    · exact he _ (by assumption)
    · rfl
  | cons e es ih =>
    obtain ⟨hx,hy,_⟩ := hi e (by simp)
    have h₁ := List.mem_range.mp hx
    have h₂ := List.mem_range.mp hy
    have ht : inside (List.range n) es := fun f hf => hi f (List.mem_cons_of_mem _ hf)
    have hs : ∀ i, i < n → step a e i = step b e i := by
      intro i h
      simp only [step, he i h, he _ h₁, he _ h₂]
    change run (step a e) es y = if y < n then run (step b e) es y else a y
    rw [ih ht _ _ hs]
    split
    · rfl
    · simp only [step, ite_eq_right (show y ≠ e.2 by omega)]

theorem boost_value {n m K : Nat} {a : State} {es : History}
    (hm : m ≤ n) (hpos : 0 < m) (hi : inside (List.range n) es) (y : Nat)
    (hy : y < n + (m-1)) :
    run (fun _ => 1) (expanded n m K a es) y =
      if y < n then run (fun i => 1 + extra m K a i) es y else m := by
  let b : State := run (fun _ => 1) (boost n m K a)
  have hb (i : Nat) : b i = if i < n then 1 + extra m K a i else 1 :=
    boost_prefix n m K a n (Nat.le_refl _) i
  have hu : ∀ i, i < m - 1 → b i = 1 := by
    intro i h
    rw [hb, ite_eq_left (by omega)]
    simp [extra, show i < m by omega]
  have hf (i : Nat) : run b (flood n m) i =
      if n ≤ i ∧ i < n + (m-1) then b i + (m-1) else b i :=
    flood_prefix hm hu _ i
  have he : ∀ i, i < n → run b (flood n m) i = 1 + extra m K a i := by
    intro i h
    rw [hf, ite_eq_right (by omega), hb, ite_eq_left h]
  unfold expanded
  rw [run_join, run_join]
  rw [replay_inside hi _ (fun i => 1 + extra m K a i) he]
  split
  · rfl
  · rw [hf, ite_eq_left (by omega), hb, ite_eq_right (by omega)]
    omega

end RA
