import RestrictedAddition.QuadFive

namespace RA.Quad
open Grouped Gate Pair

/-- A legal equality case with exactly five transfers among the four
exceptional rows. The missing pair consists of 1 and 5. -/
def forced : History :=
  [(7,2),(4,7),(6,7),(4,6),(8,6),(5,6),(3,4),(3,9),(3,7),(1,4),
   (5,3),(1,3),(0,6),(8,4),(0,4),(9,1),(0,9),(5,9),(8,3),(0,3),
   (0,5),(2,5),(0,2),(8,2),(8,5),(8,9),(8,0),(1,0),(8,7),(1,8)]

structure Tight (es : History) : Prop where
  legal : Legal (List.range 10) 5 (fun _ => 1) es
  rows : RowBound 10 5 es
  exc : exceptions 10 es = [0,1,5,8]
  size : (exceptions 10 es).length = 4
  hidden : indirect es (exceptions 10 es) = 0
  five : (induced es (exceptions 10 es)).length = 5
  strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent es x y
  forward : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent (forwardOnly es) x y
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

/-- The same two spanning trees work for both static graphs. -/
private theorem spans {es : History} (out inn : History)
    (sub : ∀ e ∈ out ++ inn, e ∈ es)
    (hub : ∀ i ∈ List.range 10, reaches 0 i out = true ∧ reaches i 0 inn = true) :
    ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent es x y := by
  have fo : out ⊆ es := fun _ e => sub _ (List.mem_append_left _ e)
  have bi : inn ⊆ es := fun _ e => sub _ (List.mem_append_right _ e)
  have link (i : Nat) (hi : i ∈ List.range 10) : SameComponent es 0 i :=
    ⟨static_of_path fo ((reaches_spec _ _ _).mp (hub i hi).1),
     static_of_path bi ((reaches_spec _ _ _).mp (hub i hi).2)⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := link x hx
  obtain ⟨oy,yo⟩ := link y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem forced_edges : induced forced [0,1,5,8] = [(0,5),(8,5),(8,0),(1,0),(1,8)] := by
  decide +kernel

theorem forced_tight : Tight forced := by
  let out : History := [(0,6),(0,4),(0,5),(0,2),(5,3),(5,9),(6,7),(9,1),(1,8)]
  let inn : History := [(3,9),(4,7),(6,7),(7,2),(2,5),(5,9),(9,1),(1,0),(8,0)]
  have sub : ∀ e ∈ out ++ inn, e ∈ forwardOnly forced := by
    unfold out inn
    decide +kernel
  have hub : ∀ i ∈ List.range 10, reaches 0 i out = true ∧ reaches i 0 inn = true := by
    unfold out inn
    decide +kernel
  have hi : inside (List.range 10) forced := by unfold inside; decide +kernel
  have hf : fresh forced := by unfold fresh; decide +kernel
  have hs : safe 5 (fun _ => 1) forced := by simp only [forced,safe]; decide +kernel
  have exc : exceptions 10 forced = [0,1,5,8] := by decide +kernel
  have eq : forced.length = unitBound 10 5 := by decide +kernel
  refine ⟨⟨hi,hf,hs⟩,(checkRows_spec hi).mp ?_,exc,by rw [exc]; rfl,?_,?_,
    spans out inn (fun e h => (List.mem_filter.mp (sub e h)).1) hub,
    spans out inn sub hub,rfl,eq,eq.trans (greedy_const_one 10 5).symm⟩
  · decide +kernel
  · rw [exc]
    decide +kernel
  · rw [exc,forced_edges]
    rfl

/-- A walk from 9 to an ordinary input of 5 cannot start.
The only transfer out of 9 goes to the exceptional row 1. -/
private theorem outside : ¬Zone forced [2,3,4,6,7,9] 5 9 := by
  rintro ⟨l,s,p,eq,_,_,walk⟩
  change Back (induced s [2,3,4,6,7,9]) p 9 at walk
  cases walk with
  | here =>
    have input : (9,5) ∈ forced := by rw [eq]; simp
    exact (show (9,5) ∉ forced by decide +kernel) input
  | @prev _ y edge _ =>
    obtain ⟨e,m⟩ := List.mem_filter.mp edge
    have old : (9,y) ∈ forced := by
      rw [eq]
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ e))
    have no : ∀ i ∈ [2,3,4,6,7,9], (9,i) ∉ forced := by decide +kernel
    exact no y (of_decide_eq_true m).2 old

/-- Any cut for 1 → 5 would have to precede 9 → 1 because 9 reaches
neither 5 nor its ordinary cone. Then the contact 5 → 9 is forbidden. -/
theorem forced_no_points : ¬Points forced [2,3,4,6,7,9] 1 5 := by
  rintro ⟨l,g⟩
  have hn : ¬path 5 1 forced := fun p =>
    (show reaches 5 1 forced ≠ true by decide +kernel) ((reaches_spec _ _ _).mpr p)
  have h9 : 9 ∈ [2,3,4,6,7,9] := by decide
  have input : (9,1) ∈ forced := by decide
  have early : (9,1) ∈ l := by
    apply Classical.byContradiction
    intro late
    exact g.late hn 9 h9 (area_parents h9 late input) (by decide)
  obtain ⟨u,v,e⟩ := List.append_of_mem input
  have carry {x : Nat} (cargo : Cargo forced [2,3,4,6,7,9] 1 (Parents l 1) (Knows forced x)) :
      reaches 9 x forced = true :=
    (reaches_spec _ _ _).mpr (cargo 9 h9 early u v e 9 h9 (pathRefl 9 u))
  rcases g.pass with direct | ⟨x,hx,zone,cargo⟩
  · exact (show reaches 9 5 forced ≠ true by decide +kernel) (carry direct)
  · have only : ∀ i ∈ [2,3,4,6,7,9], reaches 9 i forced = true → i = 9 := by decide +kernel
    exact outside (only x hx (carry cargo) ▸ zone)

/-- No exceptional row can occur first. The three later rows each
have an incoming direct transfer and 1 cannot point to 5. -/
theorem forced_not_transitive :
    ¬Transitive forced [2,3,4,6,7,9] (exceptions 10 forced) := by
  rw [forced_tight.exc]
  rintro ⟨a,b,c,d,perm,o⟩
  have first (i : Nat) (hi : i ∈ [0,1,5,8]) (ne : i ≠ a) :
      Points forced [2,3,4,6,7,9] a i := by
    have mem := perm.symm.subset hi
    simp [ne] at mem
    rcases mem with rfl | rfl | rfl
    · exact o.ab
    · exact o.ac
    · exact o.ad
  have mem : a ∈ [0,1,5,8] := perm.subset List.mem_cons_self
  simp at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (Exists.choose_spec (first 1 (by decide) (by decide))).rev (by decide)
  · exact forced_no_points (first 5 (by decide) (by decide))
  · exact (Exists.choose_spec (first 0 (by decide) (by decide))).rev (by decide)
  · exact (Exists.choose_spec (first 1 (by decide) (by decide))).rev (by decide)

/-- In fact all four links of the forced cycle exist. Use the ordinary
topological order to construct them and then restore the numerical order. -/
theorem forced_cycle :
    Points forced [2,3,4,6,7,9] 1 8 ∧ Points forced [2,3,4,6,7,9] 8 0 ∧
    Points forced [2,3,4,6,7,9] 0 5 ∧ Points forced [2,3,4,6,7,9] 5 1 := by
  let L : List Nat := [3,4,6,7,2,9]
  let T : List Nat := [2,3,4,6,7,9]
  have p : T.Perm L := by unfold T L; decide
  have ho : L.Pairwise (fun x y => (y,x) ∉ forced) := by unfold L; decide +kernel
  obtain ⟨hi,hf,_⟩ := forced_tight.legal
  have reg : ∀ y ∈ L, y < 10 ∧ regular 10 forced y = true := by unfold L; decide +kernel
  have clean : CleanRows forced L :=
    fun x y h => (regular_spec hi (reg y h).1).mp (reg y h).2 x
  have base {a b : Nat} (nd : (a::b::L).Nodup) : Loose forced L a b :=
    ⟨fun _ e => (hi _ e).2.2,hf,nd,ho,clean⟩
  have restore {a b : Nat} (pt : Points forced L a b) : Points forced T a b := by
    have area (v : Nat) (I : Pred) : Area forced T v I = Area forced L v I := by
      funext x
      change (∃ u s j, forced = u ++ (j,v)::s ∧ j ∈ T ∧ I j ∧ Back (induced s T) j x) =
        (∃ u s j, forced = u ++ (j,v)::s ∧ j ∈ L ∧ I j ∧ Back (induced s L) j x)
      simp only [induced_perm _ p,p.mem_iff]
    obtain ⟨l,e⟩ := pt
    refine ⟨l,e.pre,e.rev,?_,?_⟩
    · simpa only [Miss,NoSend,area,p.mem_iff] using e.late
    · simpa only [Cargo,Zone,area,p.mem_iff] using e.pass
  refine ⟨restore (direct (base ?_) ?_),restore (direct (base ?_) ?_),
    restore (direct (base ?_) ?_),?_⟩
  · unfold L; decide
  · decide
  · unfold L; decide
  · decide
  · unfold L; decide
  · decide
  · rcases points_total (base (a:=1) (b:=5) (by unfold L; decide))
        (base (by unfold L; decide)) with h | h
    · exact (forced_no_points (restore h)).elim
    · exact restore h

end RA.Quad
