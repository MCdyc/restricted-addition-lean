import RestrictedAddition.QuadRoutes
import RestrictedAddition.QuadExtend

namespace RA.Quad
open Grouped Gate Pair

def Transitive (es : History) (L R : List Nat) : Prop :=
  ∃ a b c d, [a,b,c,d].Perm R ∧ Ordered es L a b c d

variable {es : History} {V L R T : List Nat} {a b c d h t : Nat}

theorem clear_zero (zero : indirect es R = 0) : Gate.Clear es R := by
  intro x hx y hy ne reached
  apply Classical.byContradiction
  intro miss
  have mem : x ∈ (R.erase y).filter
      (fun i => reaches i y es && !decide ((i,y) ∈ es)) := by
    simp [List.mem_erase_of_ne ne,hx,reaches_spec,reached,miss]
  have pos : 0 < unseen es (R.erase y) y := List.length_pos_of_mem mem
  have eq := ((List.perm_cons_erase hy).map (fun i => unseen es (R.erase i) i)).sum_nat
  unfold indirect at zero
  rw [eq,List.map_cons,List.sum_cons] at zero
  omega

/-- The ordinary list returned by pad_any need not explicitly include
isolated old vertices. Restrict an area to the ordinary vertices actually
present, preserving the root and all the edges of its reverse walk. -/
private theorem shrink_area {x : Nat} {I : Pred}
    (keep : ∀ e ∈ es, (e.1 ∈ L → e.1 ∈ T) ∧ (e.2 ∈ L → e.2 ∈ T))
    (z : Area es L a I x) : Area es T a I x := by
  obtain ⟨u,s,p,cut,pl,sel,walk⟩ := z
  have root : (p,a) ∈ es := by rw [cut]; simp
  refine ⟨u,s,p,cut,(keep _ root).1 pl,sel,?_⟩
  change Back (induced s L) p x at walk
  change Back (induced s T) p x
  induction walk with
  | here => exact .here
  | @prev i j edge _ ih =>
    obtain ⟨ij,m⟩ := List.mem_filter.mp edge
    obtain ⟨il,jl⟩ := of_decide_eq_true m
    have old : (i,j) ∈ es := by
      rw [cut]
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ij))
    have k := keep _ old
    exact .prev (List.mem_filter.mpr ⟨ij,decide_eq_true ⟨k.1 il,k.2 jl⟩⟩) ih

private theorem shrink_points (sub : T ⊆ L)
    (keep : ∀ e ∈ es, (e.1 ∈ L → e.1 ∈ T) ∧ (e.2 ∈ L → e.2 ∈ T))
    (e : Points es L a b) : Points es T a b := by
  obtain ⟨l,g⟩ := e
  have cargo {x : Nat} (p : Cargo es L a (Parents l a) (Knows es x)) :
      Cargo es T a (Parents l a) (Knows es x) :=
    fun _ hp sel u s cut _ hi ip => p _ (sub hp) sel u s cut _ (sub hi) ip
  refine ⟨l,g.pre,g.rev,?_,?_⟩
  · intro no i hi ar
    exact g.late no i (sub hi)
      (shrink_area (L:=T) (fun _ _ => ⟨fun h => sub h,fun h => sub h⟩) ar)
  · rcases g.pass with p | ⟨x,hx,z,p⟩
    · exact .inl (cargo p)
    · have xt : x ∈ T := by
        obtain ⟨u,v,j,cut,jt,_,walk⟩ := shrink_area keep z
        change Back (induced v T) j x at walk
        exact back_mem jt walk
      exact .inr ⟨x,xt,shrink_area keep z,cargo p⟩

private theorem padded_order {tail : History} (nd : V.Nodup) (hi : inside V es)
    (p : (R++L).Perm V) (w : Setup (es++tail) T R t)
    (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail) (pm : [a,b,c,d].Perm R)
    (o : Ordered es L a b c d) : Ordered (es++tail) T a b c d := by
  let D := T.filter (fun i => decide (i ∉ V))
  have dn : (D++V).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp w.nd).2.1.filter _,nd,?_⟩
    intro i id j jv eq
    exact of_decide_eq_true (List.mem_filter.mp id).2 (eq.symm ▸ jv)
  have ord := order_extend hi ft w.hf p dn pm o
  have sub : T ⊆ L++D := by
    intro i it
    by_cases iv : i ∈ V
    · have il := (List.mem_append.mp (p.symm.subset iv)).resolve_left
        (fun ir => (List.nodup_append.mp w.nd).2.2 i ir i it rfl)
      exact List.mem_append.mpr (.inl il)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨it,decide_eq_true iv⟩))
  have take {i : Nat} (all : i ∈ R++T) (old : i ∈ L++D) : i ∈ T := by
    rcases List.mem_append.mp old with il | id
    · exact (List.mem_append.mp all).resolve_left fun ir =>
        (List.nodup_append.mp (p.symm.nodup nd)).2.2 i ir i il rfl
    · exact (List.mem_filter.mp id).1
  have keep : ∀ e ∈ es++tail, (e.1 ∈ L++D → e.1 ∈ T) ∧ (e.2 ∈ L++D → e.2 ∈ T) :=
    fun e he => ⟨take (w.hi e he).1,take (w.hi e he).2.1⟩
  exact ⟨shrink_points sub keep ord.ab,shrink_points sub keep ord.ac,
    shrink_points sub keep ord.ad,shrink_points sub keep ord.bc,
    shrink_points sub keep ord.bd,shrink_points sub keep ord.cd⟩

private theorem bound (w : Setup es L R t) (small : R.length ≤ t+1)
    (cl : Clear es R) (pm : [a,b,c,d].Perm R) (o : Ordered es L a b c d) :
    ((R++L).map (deg es)).sum ≤ unitBound (R.length+L.length) (t+1) := by
  have wt := Gate.setup_perm w pm
  have len : [a,b,c,d].length = 4 := rfl
  have pay := room_finish wt (by rw [pm.length_eq]; exact small)
  have cost := Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) wt o (Gate.clear_perm pm cl)
  change deg es a + deg es b + deg es c + deg es d ≤
    (L.map (room es [a,b,c,d] t)).sum + 6 at cost
  rw [len,show unitBound 4 4 = 6 from rfl] at pay
  rw [← ((pm.append_right L).map (deg es)).sum_nat,← pm.length_eq,len,
    List.map_append,List.sum_append]
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

theorem overflow_transitive (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (o : Transitive es L R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  obtain ⟨a,b,c,d,pm,ord⟩ := o
  obtain ⟨_,T,t,w,small,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  have clear : Clear (es++tail) R := by
    intro x hx y hy ne xy
    have xv := p.subset (List.mem_append_left L hx)
    exact List.mem_append.mpr (.inl (cl x hx y hy ne (Gate.restrict_path hi ft xv xy)))
  have := bound w small clear pm (padded_order nd hi p w ft pm ord)
  omega

theorem overflow_complete (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (four : R.length = 4) (full : CompletePairs es R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  have cap : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ V.length+1 :=
    fun i hiV => ⟨V,fun _ z => source_mem hi hiV z,Nat.le_succ _⟩
  obtain ⟨T,w,perm,_,_⟩ := local_setup (Nat.zero_lt_succ _) hi hf cap nd p hc
  obtain ⟨a,b,c,d,pm,ord⟩ := complete_order w four cl full
  exact overflow_transitive nd hi hf pos p hc cl ⟨a,b,c,d,pm,order_perm perm.symm ord⟩

end RA.Quad
