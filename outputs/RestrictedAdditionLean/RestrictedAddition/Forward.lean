import RestrictedAddition.Greedy

namespace RA

/-- Direct senders to target i, listed in chronological order. -/
def senders (i : Nat) : History → List Nat
  | [] => []
  | (x,y) :: es => if y = i then x :: senders i es else senders i es

theorem mem_senders {i x : Nat} {es : History} :
    x ∈ senders i es ↔ (x,i) ∈ es := by
  induction es with
  | nil => simp [senders]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    by_cases h : v = i
    · subst v
      simp [senders, ih]
    · simp [senders, ih, h, Ne.symm h]

theorem senders_nodup {es : History} (hf : fresh es) (i : Nat) :
    (senders i es).Nodup := by
  induction es with
  | nil => simp [senders]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hnot, ht⟩ := List.pairwise_cons.mp hf
    unfold senders
    split
    · next heq =>
        subst y
        refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hx
        exact (hnot _ (mem_senders.mp hx)).1 rfl
    · exact ih ht

private theorem map_sum_monotone (xs : List Nat) {a b : State}
    (h : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- An index may start above K. The bound is required only when it actually receives. -/
theorem senders_budget {K i : Nat} {a : State} {es : History}
    (hs : safe K a es) (hi : a i ≤ K ∨ senders i es ≠ []) :
    (List.map a (senders i es)).sum + a i ≤ K := by
  induction es generalizing a with
  | nil =>
    simp only [senders, List.map_nil, List.sum_nil, Nat.zero_add]
    exact hi.resolve_right (by simp [senders])
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hxy, ht⟩ := hs
    have hm : ((senders i es).map a).sum ≤
        ((senders i es).map (step a (x,y))).sum := by
      apply map_sum_monotone
      intro j _
      simp only [step]
      split
      · next h => rw [h]; omega
      · exact Nat.le_refl _
    by_cases h : y = i
    · subst y
      have hh := ih ht (.inl (by simpa [step] using hxy))
      simp only [senders, ite_true, List.map_cons, List.sum_cons]
      simp only [step, ite_true] at hh hm
      omega
    · have hh := ih ht (by simpa [step, senders, h, Ne.symm h] using hi)
      simp only [senders, h, ite_false]
      simp only [step, Ne.symm h, ite_false] at hh hm
      omega

private theorem perm_sum_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The first r terms of a sorted list minimize the sum of r distinct terms. -/
theorem prefix_minimum {n : Nat} {a : State} (hs : monoOn n a)
    {bound : Nat} (hb : bound ≤ n) {xs : List Nat}
    (hd : xs.Nodup) (hr : ∀ x ∈ xs, x < bound) :
    xs.length ≤ bound ∧ pref a xs.length ≤ (xs.map a).sum := by
  induction bound generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [pref]
    | cons x xs => exact (Nat.not_lt_zero x (hr x (by simp))).elim
  | succ k ih =>
    by_cases hm : k ∈ xs
    · have hp := List.perm_cons_erase hm
      have hlen := hp.length_eq
      have hsum := perm_sum_eq (hp.map a)
      have ht : ∀ x ∈ xs.erase k, x < k := by
        intro x hx
        have h1 := hr x (List.mem_of_mem_erase hx)
        have h2 : x ≠ k := by
          intro he
          subst x
          exact hd.not_mem_erase hx
        omega
      obtain ⟨hle, hmin⟩ := ih (by omega) (hd.erase k) ht
      have hk := hs _ k hle (by omega)
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, List.sum_cons] at hsum
      rw [hlen, pref_succ]
      constructor <;> omega
    · apply And.imp_left (fun h : xs.length ≤ k => Nat.le_succ_of_le h)
      exact ih (by omega) hd (by
        intro x hx
        have h1 := hr x hx
        have h2 : x ≠ k := fun he => hm (he ▸ hx)
        omega)

private theorem split_senders (es : History) (n : Nat) :
    (es.filter (fun e => e.2 != n)).length + (senders n es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases h : y = n <;> simp [senders, h] <;> omega

private theorem keep_senders (es : History) {n i : Nat} (hi : i < n) :
    senders i (es.filter (fun e => e.2 != n)) = senders i es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases h : y = n
    · subst y
      simp [senders, ih, Nat.ne_of_gt hi]
    · simp [senders, h, ih]

/-- Each operation contributes to the count of exactly one target. -/
theorem count_senders {es : History} {n : Nat} (h : ∀ e ∈ es, e.2 < n) :
    es.length = ((List.range n).map (fun i => (senders i es).length)).sum := by
  induction n generalizing es with
  | zero =>
    cases es with
    | nil => rfl
    | cons e es => exact (Nat.not_lt_zero _ (h e (by simp))).elim
  | succ n ih =>
    have ht : ∀ e ∈ es.filter (fun e => e.2 != n), e.2 < n := by
      intro e he
      obtain ⟨hmem,hne⟩ := List.mem_filter.mp he
      have he1 := h e hmem
      simp at hne
      omega
    have count := ih ht
    have eq : ((List.range n).map (fun i =>
          (senders i (es.filter (fun e => e.2 != n))).length)) =
        (List.range n).map (fun i => (senders i es).length) := by
      apply List.map_congr_left
      intro i hi
      rw [keep_senders es (List.mem_range.mp hi)]
    rw [eq] at count
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact ((split_senders es n).symm.trans (congrArg (· + (senders n es).length) count))

/-- For every legal schedule where the sender has smaller index than the
target, the sorted greedy construction attains an upper bound. -/
theorem forward_bound {n K : Nat} {a : State} {es : History}
    (hs : monoOn n a) (hl : Legal (List.range n) K a es) (hf : ∀ e ∈ es, e.1 < e.2) :
    es.length ≤ greedy n K a := by
  obtain ⟨hin, hfr, hsafe⟩ := hl
  rw [count_senders (n := n) (fun e he => List.mem_range.mp (hin e he).2.1)]
  apply map_sum_monotone
  intro i hi
  by_cases hn : senders i es = []
  · simp [hn]
  have hb := senders_budget hsafe (i := i) (.inr hn)
  obtain ⟨hsize,hmin⟩ := prefix_minimum hs (Nat.le_of_lt (List.mem_range.mp hi))
    (senders_nodup hfr i) (fun x hx => hf (x,i) (mem_senders.mp hx))
  exact le_cap hsize (by omega)


/-- A topological order of all vertices, listed from targets back to senders.
Each pair of positions in the list forbids an edge from the earlier position
to the later position. -/
def ReverseTopo (n : Nat) (es : History) : Prop :=
  ∃ vs : List Nat, vs.Perm (List.range n) ∧ vs.Pairwise (fun x y => (x,y) ∉ es)

/-- A relaxation recording just the distinct direct senders and the budget
at the initial prices. Its first index is the reverse topological order. -/
private def Direct (K : Nat) (a : State) : List Nat → Nat → Prop
  | [], q => q = 0
  | x :: vs, q => ∃ (xs : List Nat) (r : Nat),
      xs.Nodup ∧ (∀ i ∈ xs, i ∈ vs) ∧
      (xs = [] ∨ (xs.map a).sum + a x ≤ K) ∧
      q = xs.length + r ∧ Direct K a vs r

private theorem direct_of_order {K : Nat} {a : State} {es : History}
    (hfr : fresh es) (hb : safe K a es)
    {vs : List Nat} (hp : vs.Pairwise (fun x y => (x,y) ∉ es))
    (hin : ∀ x ∈ vs, ∀ y ∈ senders x es, y ∈ vs ∧ y ≠ x) :
    Direct K a vs (vs.map (fun i => (senders i es).length)).sum := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    obtain ⟨hpair, hp'⟩ := List.pairwise_cons.mp hp
    refine ⟨senders x es, _, senders_nodup hfr x, ?_, ?_, rfl, ih hp' ?_⟩
    · intro i hi
      obtain ⟨him, hne⟩ := hin x (by simp) i hi
      exact (List.mem_cons.mp him).resolve_left hne
    · by_cases hz : senders x es = []
      · exact .inl hz
      · exact .inr (senders_budget hb (.inr hz))
    · intro i him j hj
      obtain ⟨hjm, hne⟩ := hin i (by simp [him]) j hj
      refine ⟨(List.mem_cons.mp hjm).resolve_left ?_, hne⟩
      intro he
      subst j
      exact hpair i him (mem_senders.mp hj)

/-- Move the larger initial value one position closer to the head of the
reverse order. If y sent to x, replace this by x sending to y, and exchange
the two lists of other senders. The new y still pays the old combined price
of x and y. The new x can afford the old senders of y. -/
private theorem direct_exchange {K x y q : Nat} {a : State} {vs : List Nat}
    (hxy : a x ≤ a y) (hn : x ∉ vs)
    (h : Direct K a (x :: y :: vs) q) :
    Direct K a (y :: x :: vs) q := by
  obtain ⟨xs, r, hx, hxv, hxb, hr, ht⟩ := h
  obtain ⟨ys, s, hy, hyv, hyb, hs, htail⟩ := ht
  by_cases he : y ∈ xs
  · have hsub : ∀ z ∈ xs.erase y, z ∈ vs := by
      intro z hz
      refine (List.mem_cons.mp (hxv z (List.mem_of_mem_erase hz))).resolve_left ?_
      intro heq
      subst z
      exact hx.not_mem_erase hz
    have hperm := List.perm_cons_erase he
    have hlen := hperm.length_eq
    have hsum := perm_sum_eq (hperm.map a)
    have hpos := hxb.resolve_left (fun hz => by simp [hz] at he)
    refine ⟨x :: xs.erase y, ys.length + s, List.nodup_cons.mpr
      ⟨fun hm => hn (hsub _ hm), hx.erase _⟩, ?_, .inr ?_, ?_,
      ys, s, hy, hyv, ?_, rfl, htail⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (hsub z hz)
    · simp only [List.map_cons, List.sum_cons] at hsum ⊢
      omega
    · simp only [List.length_cons] at hlen ⊢
      omega
    · exact hyb.imp_right (fun hh => Nat.le_trans (Nat.add_le_add_left hxy _) hh)
  · refine ⟨ys, xs.length + s, hy, ?_, hyb, by omega,
      xs, s, hx, ?_, hxb, rfl, htail⟩
    · intro z hz
      exact List.mem_cons_of_mem _ (hyv z hz)
    · intro z hz
      refine (List.mem_cons.mp (hxv z hz)).resolve_left ?_
      intro heq
      subst z
      exact he hz

private theorem direct_move_head {K x q : Nat} {a : State} {l r : List Nat}
    (hmax : ∀ y ∈ l, a y ≤ a x) (hnd : (l ++ x :: r).Nodup)
    (h : Direct K a (l ++ x :: r) q) :
    Direct K a (x :: (l ++ r)) q := by
  induction l generalizing q with
  | nil => exact h
  | cons y l ih =>
    rw [List.cons_append] at h hnd
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨ys, s, hy, hyv, hyb, hs, ht⟩ := h
    have p : (l ++ x :: r).Perm (x :: (l ++ r)) := List.perm_middle
    have hh : Direct K a (y :: x :: (l ++ r)) q :=
      ⟨ys, s, hy, fun i hi => p.mem_iff.mp (hyv i hi), hyb, hs,
        ih (fun i hi => hmax i (by simp [hi])) hnd' ht⟩
    have hn' : y ∉ l ++ r :=
      fun hm => hn (p.mem_iff.mpr (List.mem_cons_of_mem _ hm))
    exact direct_exchange (hmax y (by simp)) hn' hh

private theorem direct_bound {n K q : Nat} {a : State} {vs : List Nat}
    (hs : monoOn n a) (hp : vs.Perm (List.range n)) (h : Direct K a vs q) :
    q ≤ greedy n K a := by
  induction n generalizing q vs with
  | zero =>
    have hz : vs = [] := hp.eq_nil
    subst vs
    simp [Direct] at h
    simp [greedy, h]
  | succ n ih =>
    have hp' : vs.Perm (n :: List.range n) := by
      rw [List.range_succ] at hp
      exact hp.trans List.perm_append_comm
    have hm : n ∈ vs := hp'.mem_iff.mpr (by simp)
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hm
    have hmax : ∀ i ∈ l, a i ≤ a n := by
      intro i hi
      have hi' := List.mem_range.mp (hp.mem_iff.mp (by simp [hi] : i ∈ l ++ n :: r))
      exact hs i n (by omega) (by omega)
    have hnd := hp.symm.nodup List.nodup_range
    have p : (l ++ n :: r).Perm (n :: (l ++ r)) := List.perm_middle
    have p' := (p.symm.trans hp').cons_inv
    obtain ⟨xs, t, hd, hv, hb, he, htail⟩ := direct_move_head hmax hnd h
    have ht := ih (fun i j hij hj => hs i j hij (by omega)) p' htail
    have hcap : xs.length ≤ cap K a n := by
      rcases hb with hnil | hb
      · simp [hnil]
      obtain ⟨hle, hmin⟩ := prefix_minimum hs (show n ≤ n+1 by omega) hd
        (fun x hx => List.mem_range.mp (p'.mem_iff.mp (hv x hx)))
      exact le_cap hle (by omega)
    have hstep : greedy (n+1) K a = greedy n K a + cap K a n := by
      simp [greedy, List.range_succ, List.sum_append]
    omega

/-- Conditional upper bound for all acyclic histories. The topological
order need not agree with the sorting of the initial values. -/
theorem dag_bound {n K : Nat} {a : State} {es : History}
    (hs : monoOn n a) (hl : Legal (List.range n) K a es) (hd : ReverseTopo n es) :
    es.length ≤ greedy n K a := by
  obtain ⟨vs, hp, htop⟩ := hd
  obtain ⟨hin, hfr, hb⟩ := hl
  have hrel : ∀ x ∈ vs, ∀ y ∈ senders x es, y ∈ vs ∧ y ≠ x := by
    intro x _ y hy
    obtain ⟨hm, _, hne⟩ := hin (y,x) (mem_senders.mp hy)
    exact ⟨hp.mem_iff.mpr hm, hne⟩
  have h := direct_bound hs hp (direct_of_order hfr hb htop hrel)
  rw [perm_sum_eq (hp.map _)] at h
  rw [count_senders (n := n) (fun e he => List.mem_range.mp (hin e he).2.1)]
  exact h

end RA

