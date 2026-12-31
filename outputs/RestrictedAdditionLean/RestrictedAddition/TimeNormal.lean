import RestrictedAddition.MaxLoss

namespace RA.TimeNormal
open Pair

variable {V W : List Nat} {es p q f : History} {x h : Nat}

/-- Group all transfers admitting descending continuation to x at the end.
    The displayed paths use the original times, and the new order can
    only lose labels. -/
structure LateCone (es : History) (x : Nat) (p q : History) : Prop where
  perm : (p ++ q).Perm es
  free : ∀ e ∈ p, e.2 ≠ x
  sub : q.Sublist es
  root : ∀ e ∈ q, ∃ l r, es = l ++ e :: r ∧ path e.2 x l.reverse
  keep : ∀ i j, path i j (p ++ q) → path i j es

theorem LateCone.desc (c : LateCone es x p q) (e : Edge) (he : e ∈ q) :
    path e.1 x es.reverse ∧ path e.2 x es.reverse := by
  obtain ⟨l,r,eq,t⟩ := c.root e he
  rw [eq,List.reverse_append,List.reverse_cons,List.append_assoc]
  have a : path e.1 x (e :: l.reverse) := .inr ⟨rfl,t⟩
  exact ⟨pathMono (List.sublist_append_right _ _) a,
    pathMono (List.sublist_append_right _ _) (show path e.2 x (e :: l.reverse) from .inl t)⟩

private theorem split {i j : Nat} (a : path i j (p ++ q)) :
    ∃ z, path i z p ∧ path z j q := by
  induction p generalizing i with
  | nil => exact ⟨i,rfl,a⟩
  | cons e p ih =>
    rcases a with a | ⟨rfl,a⟩
    · obtain ⟨z,b,d⟩ := ih a
      exact ⟨z,.inl b,d⟩
    · obtain ⟨z,b,d⟩ := ih a
      exact ⟨z,.inr ⟨rfl,b⟩,d⟩

private theorem no_start {i j : Nat}
    (none : ∀ e ∈ q, e.1 ≠ i) (a : path i j q) : i = j := by
  induction q with
  | nil => exact a
  | cons e q ih =>
    rcases a with a|a
    · exact ih (fun f hf => none f (List.mem_cons_of_mem _ hf)) a
    · exact (none e List.mem_cons_self a.1.symm).elim

private theorem no_finish {i j : Nat}
    (none : ∀ e ∈ p, e.2 ≠ j) (a : path i j p) : i = j := by
  induction p generalizing i with
  | nil => exact a
  | cons e p ih =>
    have nxt := fun i (t : path i j p) => ih
      (fun f hf => none f (List.mem_cons_of_mem _ hf)) t
    rcases a with a|a
    · exact nxt _ a
    · exact (none e List.mem_cons_self (nxt _ a.2)).elim

private theorem snoc (c : LateCone es x p q) (e : Edge) :
    ∃ a b, LateCone (es ++ [e]) x a b := by
  by_cases t : path e.2 x es.reverse
  · refine ⟨p,q++[e],?_,c.free,c.sub.append_right _,?_,?_⟩
    · rw [← List.append_assoc]
      exact c.perm.append_right _
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · obtain ⟨l,r,eq,u⟩ := c.root f hf
        exact ⟨l,r++[e],by rw [eq,List.append_assoc,List.cons_append],u⟩
      · obtain rfl := List.mem_singleton.mp hf
        exact ⟨es,[],rfl,t⟩
    · intro i j a
      rw [← List.append_assoc] at a
      obtain ⟨z,b,d⟩ := split a
      exact join_path (c.keep _ _ b) d
  · refine ⟨p++[e],q,?_,?_,c.sub.trans (List.sublist_append_left _ _),?_,?_⟩
    · have sw : ([e] ++ q).Perm (q ++ [e]) := List.perm_append_comm
      rw [List.append_assoc]
      apply (sw.append_left p).trans
      rw [← List.append_assoc]
      exact c.perm.append_right _
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact c.free _ hf
      · obtain rfl := List.mem_singleton.mp hf
        exact fun h => t (h ▸ pathRefl _ _)
    · intro f hf
      obtain ⟨l,r,eq,u⟩ := c.root f hf
      exact ⟨l,r++[e],by rw [eq,List.append_assoc,List.cons_append],u⟩
    · intro i j a
      rw [List.append_assoc,List.cons_append,List.nil_append] at a
      obtain ⟨z,b,d⟩ := split a
      rcases d with d|⟨rfl,d⟩
      · exact pathMono (List.sublist_append_left _ _) (c.keep _ _ (join_path b d))
      · have eq : e.2 = j := no_start (fun f hf eq => t (eq ▸ (c.desc _ hf).1)) d
        have before := c.keep _ _ (join_path b (pathRefl _ _))
        exact join_path before (show path e.1 j [e] from .inr ⟨rfl,eq⟩)

theorem late_cone (es : History) (x : Nat) : ∃ p q, LateCone es x p q := by
  suffices ∀ l : History, ∃ p q, LateCone l.reverse x p q by
    simpa using this es.reverse
  intro l
  induction l with
  | nil => exact ⟨[],[],.refl _,by simp,.refl _,by simp,fun _ _ a => a⟩
  | cons e l ih =>
    obtain ⟨p,q,c⟩ := ih
    rw [List.reverse_cons]
    exact snoc c e

def Unused (es : History) (x : Nat) (W : List Nat) : Prop :=
  ∀ y ∈ W, x ≠ y ∧ ¬adj es x y

def fan (x : Nat) (W : List Nat) : History := W.map (fun y => (x,y))

private theorem fan_fresh (hf : fresh es) (nd : W.Nodup) (free : Unused es x W) :
    fresh (fan x W ++ es) := by
  induction W with
  | nil => exact hf
  | cons y W ih =>
    have h := List.nodup_cons.mp nd
    have ne := free _ List.mem_cons_self
    refine List.pairwise_cons.mpr ⟨?_,ih h.2 (fun z hz => free z (List.mem_cons_of_mem _ hz))⟩
    intro f hf'
    change (x,y) ≠ f ∧ (x,y) ≠ f.swap
    rcases List.mem_append.mp hf' with hm | hm
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      exact ⟨fun eq => h.1 ((show z = y from (congrArg Prod.snd eq).symm) ▸ hz),
        fun eq => ne.1 (congrArg Prod.snd eq).symm⟩
    · constructor
      · exact fun eq => ne.2 (.inl (eq.symm ▸ hm))
      · intro eq
        have sw : (y,x) = f := congrArg Prod.swap eq
        exact ne.2 (.inr (sw.symm ▸ hm))

private theorem fan_ready (c : LateCone es x p q) (hi : inside V es)
    (hf : fresh es) (hx : x ∈ V) (nd : W.Nodup) (sub : W ⊆ V) (free : Unused es x W) :
    inside V (p ++ fan x W ++ q) ∧ fresh (p ++ fan x W ++ q) ∧
      (p ++ fan x W ++ q).length = es.length + W.length := by
  have perm : (p ++ fan x W ++ q).Perm (fan x W ++ es) := by
    apply ((List.perm_append_comm (l₁:=p) (l₂:=fan x W)).append_right q).trans
    rw [List.append_assoc]
    exact c.perm.append_left _
  refine ⟨?_,perm.symm.pairwise (fan_fresh hf nd free) ?_,?_⟩
  · intro e he
    rcases List.mem_append.mp (perm.subset he) with he | he
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
      exact ⟨hx,sub hy,(free _ hy).1⟩
    · exact hi _ he
  · exact fun h => ⟨Ne.symm h.1,fun eq => h.2 (congrArg Prod.swap eq.symm)⟩
  · rw [perm.length_eq,List.length_append,fan,List.length_map,Nat.add_comm]

private theorem fan_path {i j : Nat} (a : path i j (fan x W)) :
    i = j ∨ (i = x ∧ j ∈ W) := by
  induction W generalizing i with
  | nil => exact .inl a
  | cons y W ih =>
    rcases a with a|⟨rfl,a⟩
    · exact (ih a).imp_right (fun t => ⟨t.1,List.mem_cons_of_mem _ t.2⟩)
    · exact .inr ⟨rfl,List.mem_cons.mpr ((ih a).imp Eq.symm And.right)⟩

theorem LateCone.change (c : LateCone es x p q) (W : List Nat)
    {i j : Nat} (a : path i j (p ++ fan x W ++ q)) :
    path i j es ∨ (i = x ∧ ∃ y ∈ W, path y j q) := by
  rw [List.append_assoc] at a
  obtain ⟨u,ip,s⟩ := split a
  obtain ⟨y,t,d⟩ := split s
  rcases fan_path t with rfl|⟨rfl,m⟩
  · exact .inl (c.keep _ _ (join_path ip d))
  · exact .inr ⟨no_finish c.free ip,y,m,d⟩

/-- Rows which can be charged by the extra sends. -/
def Paid (V : List Nat) (es : History) (h x : Nat) (q : History) (W : List Nat) (j : Nat) :=
  h ≤ width V es j ∧ ¬path x j es ∧ ∃ y ∈ W, path y j q

noncomputable def hits (V : List Nat) (es : History) (h x : Nat) (q : History) (W : List Nat) :=
  V.filter (fun j => @decide (Paid V es h x q W j) (Classical.propDecidable _))

theorem mem_hits {i : Nat} :
    i ∈ hits V es h x q W ↔ i ∈ V ∧ Paid V es h x q W i := by
  simp [hits]

private theorem width_add (nd : V.Nodup) {i : Nat}
    (step : ∀ z, path z i f → path z i es ∨ z = x) :
    width V f i ≤ width V es i + 1 := by
  have sub : V.filter (fun z => reaches z i f) ⊆ x :: V.filter (fun z => reaches z i es) := by
    intro z hz
    obtain ⟨m,r⟩ := List.mem_filter.mp hz
    rcases step z ((reaches_spec _ _ _).mp r) with t|t
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,(reaches_spec _ _ _).mpr t⟩)
    · exact List.mem_cons.mpr (.inl t)
  exact List.Nodup.length_le_of_subset (nd.filter _) sub

private theorem width_less (nd : V.Nodup) {i : Nat}
    (step : ∀ z, path z i f → path z i es) :
    width V f i ≤ width V es i := by
  unfold width
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro z hz
  obtain ⟨m,r⟩ := List.mem_filter.mp hz
  exact List.mem_filter.mpr ⟨m,(reaches_spec _ _ _).mpr (step z ((reaches_spec _ _ _).mp r))⟩

private theorem count {P : Nat → Bool} {s t : Nat → Nat}
    (base : ∀ i, s i ≤ t i + 1) (same : ∀ i, P i ≠ true → s i ≤ t i) (B : List Nat) :
    (B.map s).sum ≤ (B.map t).sum + (B.filter P).length := by
  induction B with
  | nil => simp
  | cons i B ih =>
    by_cases yes : P i = true
    · have := base i
      simp only [List.map_cons,List.sum_cons,List.filter_cons,yes,ite_true,List.length_cons]
      omega
    · have := same i yes
      simp only [List.map_cons,List.sum_cons,List.filter_cons,ite_eq_right yes]
      omega

private theorem paid_bound (c : LateCone es x p q) (nd : V.Nodup) (W : List Nat) :
    rowOverflow V (p ++ fan x W ++ q) h ≤ rowOverflow V es h + (hits V es h x q W).length := by
  classical
  let f := p ++ fan x W ++ q
  have add (i : Nat) : width V f i ≤ width V es i + 1 :=
    width_add (x:=x) nd (fun _ a => (c.change W a).imp_right And.left)
  unfold rowOverflow hits
  apply count
  · intro i
    have := add i
    unfold f at this
    omega
  · intro i no
    have np : ¬Paid V es h x q W i := fun y => no (decide_eq_true y)
    by_cases high : h ≤ width V es i
    · have le : width V f i ≤ width V es i := by
        apply width_less nd
        intro z hz
        rcases c.change W hz with a|⟨rfl,a⟩
        · exact a
        · exact Classical.byContradiction fun t => np ⟨high,t,a⟩
      exact Nat.sub_le_sub_right le _
    · have := add i
      unfold f at this
      omega

/-- Strict Hall inequality for any nonempty group of unused partners.
    The suffix does not depend on the group. -/
theorem hall (r : Peak V es h) (c : LateCone es x p q) (hx : x ∈ V)
    (nd : W.Nodup) (sub : W ⊆ V) (free : Unused es x W) (ne : W ≠ []) :
    W.length < (hits V es h x q W).length := by
  obtain ⟨hi,hf,eq⟩ := fan_ready c r.hi r.hf hx nd sub free
  have pos := List.length_pos_iff.mpr ne
  have low := r.cost hi hf (by omega)
  have high := paid_bound (h:=h) c r.nd W
  omega

/-- In particular some such row is outside the entire group. -/
theorem escape (r : Peak V es h) (c : LateCone es x p q) (hx : x ∈ V)
    (nd : W.Nodup) (sub : W ⊆ V) (free : Unused es x W) (ne : W ≠ []) :
    ∃ j ∈ V, j ∉ W ∧ h ≤ width V es j ∧ ¬path x j es ∧ ∃ y ∈ W, path y j q := by
  have lt := hall r c hx nd sub free ne
  apply Classical.byContradiction
  intro none
  have ss : hits V es h x q W ⊆ W := by
    intro j hj
    obtain ⟨m,high,miss,t⟩ := mem_hits.mp hj
    exact Classical.byContradiction (fun k => none ⟨j,m,k,high,miss,t⟩)
  have dn : (hits V es h x q W).Nodup := r.nd.filter _
  exact Nat.not_le_of_lt lt (dn.length_le_of_subset ss)

private theorem starts {i j : Nat} (a : path i j q) (ne : i ≠ j) :
    ∃ e ∈ q, e.1 = i := by
  induction q with
  | nil => exact (ne a).elim
  | cons e q ih =>
    rcases a with a|⟨rfl,_⟩
    · obtain ⟨f,m,k⟩ := ih a
      exact ⟨f,List.mem_cons_of_mem _ m,k⟩
    · exact ⟨e,List.mem_cons_self,rfl⟩

private theorem ends {i j : Nat} (a : path i j q) (ne : i ≠ j) :
    ∃ e ∈ q, e.2 = j := by
  induction q generalizing i with
  | nil => exact (ne a).elim
  | cons e q ih =>
    by_cases k : e.2 = j
    · exact ⟨e,List.mem_cons_self,k⟩
    · rcases a with a|⟨_,a⟩
      · obtain ⟨f,m,t⟩ := ih a ne
        exact ⟨f,List.mem_cons_of_mem _ m,t⟩
      · obtain ⟨f,m,t⟩ := ih a k
        exact ⟨f,List.mem_cons_of_mem _ m,t⟩

/-- All terminal rows counted by Hall also admit descending paths to x,
    even when the charged increasing path has length zero. -/
theorem hit_paths (r : Peak V es h) (c : LateCone es x p q) (hx : x ∈ V)
    (sub : W ⊆ V) (free : Unused es x W) {j : Nat} (hj : j ∈ hits V es h x q W) :
    path j x es.reverse ∧ ∃ y ∈ W, path y j es := by
  obtain ⟨_,_,_,y,hy,t⟩ := mem_hits.mp hj
  refine ⟨?_,y,hy,pathMono c.sub t⟩
  by_cases k : y = j
  · subst j
    have ys : [y] ⊆ W := fun _ hm => (List.mem_singleton.mp hm).symm ▸ hy
    obtain ⟨z,_,out,_,_,u,m,a⟩ := escape r c hx (W:=[y]) (by simp)
      (ys.trans sub) (fun i hi => free i (ys hi)) (by simp)
    obtain ⟨e,he,eq⟩ := starts a (fun h => out (h ▸ m))
    exact (eq.trans (List.mem_singleton.mp m)) ▸ (c.desc _ he).1
  · obtain ⟨e,he,eq⟩ := ends t k
    exact eq ▸ (c.desc _ he).2

variable {L R : List Nat}

def High (V : List Nat) (es : History) (h : Nat) (i : Nat) :=
  decide (h ≤ width V es i)

/-- The high rows that can absorb payments in the exceptional part. -/
noncomputable def outside (V : List Nat) (es : History) (h x : Nat) (q : History)
    (W R : List Nat) :=
  (hits V es h x q W).filter (fun j => decide (j ∈ R))

theorem mem_outside {i : Nat} :
    i ∈ outside V es h x q W R ↔ i ∈ hits V es h x q W ∧ i ∈ R := by
  simp [outside]

/-- For a final segment of the topological order of ordinary rows,
    consider all its unused partners of an earlier ordinary row x.
    All payments outside this group must go to exceptional rows. -/
theorem clean_hall (r : Peak V es h) (c : LateCone es x p q)
    (pr : (R++L).Perm V) (hc : CleanRows es L)
    (ho : L.Pairwise (fun a b => (b,a) ∉ es)) (hx : x ∈ L)
    {k : Nat} (prior : L.idxOf x < k)
    (nd : W.Nodup) (ne : W ≠ [])
    (spec : ∀ y, y ∈ W ↔ y ∈ L ∧ k ≤ L.idxOf y ∧ ¬adj es x y) :
    (W.filter (fun j => !High V es h j)).length < (outside V es h x q W R).length := by
  have ndL := (List.nodup_append.mp (pr.symm.nodup r.nd)).2.1
  have lv : L ⊆ V := fun _ hl => pr.subset (List.mem_append.mpr (.inr hl))
  have sub : W ⊆ V := fun y m => lv ((spec y).mp m).1
  have free : Unused es x W := by
    intro y m
    obtain ⟨_,le,na⟩ := (spec y).mp m
    exact ⟨fun eq => Nat.not_lt_of_ge le (eq ▸ prior),na⟩
  have all := hall r c (lv hx) nd sub free ne
  have cap : hits V es h x q W ⊆ W.filter (High V es h) ++ outside V es h x q W R := by
    intro j hj
    obtain ⟨mj,high,miss,y,hy,t⟩ := mem_hits.mp hj
    rcases List.mem_append.mp (pr.symm.subset mj) with exc|ord
    · exact List.mem_append.mpr (.inr (mem_outside.mpr ⟨hj,exc⟩))
    obtain ⟨yl,le,_⟩ := (spec y).mp hy
    have late : k ≤ L.idxOf j := by
      by_cases eq : y = j
      · exact eq ▸ le
      · exact Nat.le_trans le (Nat.le_of_lt (order_lt ndL ho yl ord eq
          (hc y j ord eq (pathMono c.sub t))))
    have no : ¬adj es x j := by
      rintro (e|e)
      · exact miss (pathOfEdge e)
      · have before := order_lt ndL ho ord hx (r.hi _ e).2.2 e
        omega
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr
      ⟨(spec j).mpr ⟨ord,late,no⟩,decide_eq_true high⟩))
  have hn : (hits V es h x q W).Nodup := r.nd.filter _
  have bound := hn.length_le_of_subset cap
  have cnt := (List.filter_append_perm (High V es h) W).length_eq
  rw [List.length_append] at bound cnt
  omega

/-- In particular, the last unused ordinary partner must itself reach an
    exceptional row in the suffix. That row cannot know x, but admits a
    decreasing path back to it. -/
theorem last_gap (r : Peak V es h) (c : LateCone es x p q)
    (pr : (R++L).Perm V) (hc : CleanRows es L)
    (ho : L.Pairwise (fun a b => (b,a) ∉ es)) (hx : x ∈ L)
    {y : Nat} (hy : y ∈ L) (later : L.idxOf x < L.idxOf y)
    (hole : ¬adj es x y)
    (last : ∀ z ∈ L, L.idxOf y ≤ L.idxOf z → ¬adj es x z → z = y) :
    ∃ j ∈ R, h ≤ width V es j ∧ ¬path x j es ∧ path y j q ∧ path j x es.reverse := by
  have spec : ∀ z, z ∈ [y] ↔ z ∈ L ∧ L.idxOf y ≤ L.idxOf z ∧ ¬adj es x z := by
    intro z
    constructor
    · intro hm
      obtain rfl := List.mem_singleton.mp hm
      exact ⟨hy,Nat.le_refl _,hole⟩
    · rintro ⟨m,t,no⟩
      exact List.mem_singleton.mpr (last _ m t no)
  have n := clean_hall r c pr hc ho hx later (W:=[y]) (by simp) (by simp) spec
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (Nat.lt_of_le_of_lt (Nat.zero_le _) n))
  obtain ⟨hj,exc⟩ := mem_outside.mp m
  obtain ⟨_,high,miss,z,k,t⟩ := mem_hits.mp hj
  have lv : L ⊆ V := fun _ hl => pr.subset (List.mem_append.mpr (.inr hl))
  have one : [y] ⊆ V := by simp [lv hy]
  have free : Unused es x [y] := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨fun e => Nat.lt_irrefl _ (e ▸ later),hole⟩
  exact ⟨j,exc,high,miss,(List.mem_singleton.mp k) ▸ t,
    (hit_paths r c (lv hx) one free hj).1⟩

/-- A simultaneous insertion for an arbitrary history. It is useful
    after a cut destroys all decreasing paths from W back to x. -/
theorem insert (hi : inside V es) (hf : fresh es) (hx : x ∈ V)
    (nd : W.Nodup) (sub : W ⊆ V) (free : Unused es x W)
    (no : ∀ y ∈ W, ¬path y x es.reverse) :
    ∃ f : History, inside V f ∧ fresh f ∧ f.length = es.length + W.length ∧
      ∀ i j, path i j f → path i j es ∨ (i = x ∧ j ∈ W) := by
  obtain ⟨p,q,c⟩ := late_cone es x
  obtain ⟨fi,ff,eq⟩ := fan_ready c hi hf hx nd sub free
  refine ⟨_,fi,ff,eq,?_⟩
  intro i j t
  rcases c.change W t with a|⟨rfl,y,m,s⟩
  · exact .inl a
  · have same : y = j := no_start (fun e he z => no _ m (z ▸ (c.desc _ he).1)) s
    exact .inr ⟨rfl,same ▸ m⟩

end RA.TimeNormal
