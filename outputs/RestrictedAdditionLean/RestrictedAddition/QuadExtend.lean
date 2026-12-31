import RestrictedAddition.QuadOrder

namespace RA.Quad
open Grouped Gate Pair

variable {L T R B D : List Nat} {g tail es : History} {a b c d : Nat}

private theorem points_perm (p : T.Perm L) (h : Points es L a b) :
    Points es T a b := by
  have area (v : Nat) (I : Pred) : Area es T v I = Area es L v I := by
    funext x
    change (∃ u s j, es = u ++ (j,v)::s ∧ j ∈ T ∧ I j ∧ Back (induced s T) j x) =
      (∃ u s j, es = u ++ (j,v)::s ∧ j ∈ L ∧ I j ∧ Back (induced s L) j x)
    simp only [induced,p.mem_iff]
  obtain ⟨l,e⟩ := h
  refine ⟨l,e.pre,e.rev,?_,?_⟩
  · simpa only [Miss,NoSend,area,p.mem_iff] using e.late
  · simpa only [Cargo,Zone,area,p.mem_iff] using e.pass

theorem order_perm (p : T.Perm L) (ord : Ordered es L a b c d) :
    Ordered es T a b c d :=
  ⟨points_perm p ord.ab, points_perm p ord.ac, points_perm p ord.ad,
   points_perm p ord.bc, points_perm p ord.bd, points_perm p ord.cd⟩

private theorem split_old {u s : History} {e : Edge}
    (eq : g ++ tail = u ++ e::s) (no : e ∉ tail) :
    ∃ r, g = u ++ e::r ∧ s = r ++ tail := by
  rcases List.append_eq_append_iff.mp eq with ⟨v,_,ev⟩ | ⟨v,gv,ev⟩
  · exact (no (by rw [ev]; simp)).elim
  cases v with
  | nil => exact (no (by rw [← List.nil_append tail,← ev]; simp)).elim
  | cons f v =>
    obtain ⟨rfl,es⟩ := List.cons.inj ev
    exact ⟨v,gv,es⟩

private theorem in_old {x : Nat} (nd : (D++B).Nodup) (xb : x ∈ B) (xl : x ∈ L++D) :
    x ∈ L :=
  (List.mem_append.mp xl).resolve_right fun xd => (List.nodup_append.mp nd).2.2 x xd x xb rfl

/-- A walk starting in B cannot leave the original block. This also
locates the root transfer in g and recovers the same old suffix. -/
private theorem walk_old {u s : History} {x p : Nat}
    (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail) (nd : (D++B).Nodup)
    (eq : g ++ tail = u ++ (p,a)::s) (hp : p ∈ L++D)
    (xb : x ∈ B) (walk : Back (induced s (L++D)) p x) :
    ∃ r, g = u ++ (p,a)::r ∧ s = r ++ tail ∧ p ∈ L ∧ Back (induced r L) p x := by
  induction walk with
  | here =>
    obtain ⟨r,gr,sr⟩ := split_old eq (ft p xb a)
    exact ⟨r,gr,sr,in_old nd xb hp,.here⟩
  | @prev i j edge _ ih =>
    obtain ⟨ij,m⟩ := List.mem_filter.mp edge
    obtain ⟨il,jl⟩ := of_decide_eq_true m
    have sent : (i,j) ∈ g ++ tail := by
      rw [eq]
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ij))
    have jb := (gi _ ((List.mem_append.mp sent).resolve_right (ft i xb j))).2.1
    obtain ⟨r,gr,sr,pl,back⟩ := ih jb
    rw [sr] at ij
    exact ⟨r,gr,sr,pl,.prev (List.mem_filter.mpr
      ⟨(List.mem_append.mp ij).resolve_right (ft i xb j),
        decide_eq_true ⟨in_old nd xb il,in_old nd jb jl⟩⟩) back⟩

private theorem zone_more {x : Nat} (z : Zone g L a x) :
    Zone (g++tail) (L++D) a x := by
  obtain ⟨u,v,j,eq,hj,_,walk⟩ := z
  refine ⟨u,v++tail,j,by rw [eq,List.append_assoc,List.cons_append],
    List.mem_append.mpr (.inl hj),trivial,?_⟩
  change Back (induced v L) j x at walk
  change Back (induced (v++tail) (L++D)) j x
  induction walk with
  | here => exact .here
  | prev edge _ ih =>
    obtain ⟨e,mem⟩ := List.mem_filter.mp edge
    obtain ⟨il,jl⟩ := of_decide_eq_true mem
    exact .prev (List.mem_filter.mpr ⟨List.mem_append.mpr (.inl e),
      decide_eq_true ⟨List.mem_append.mpr (.inl il),List.mem_append.mpr (.inl jl)⟩⟩) ih

private theorem start_in_block {x p : Nat} (gi : inside B g) (hp : p ∈ B) (e : path x p g) :
    x ∈ B := by
  induction g with
  | nil => exact (show x = p from e).symm ▸ hp
  | cons edge rest ih =>
    rcases e with e | ⟨rfl,_⟩
    · exact ih (fun z hz => gi z (List.mem_cons_of_mem edge hz)) e
    · exact (gi _ List.mem_cons_self).1

private theorem points_more (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (hf : fresh (g++tail)) (nd : (D++B).Nodup) (hb : b ∈ B) (h : Points g L a b) :
    Points (g++tail) (L++D) a b := by
  obtain ⟨l,e⟩ := h
  have sub : g.Sublist (g++tail) := List.sublist_append_left _ _
  have cargo {x : Nat} (c : Cargo g L a (Parents l a) (Knows g x)) :
      Cargo (g++tail) (L++D) a (Parents l a) (Knows (g++tail) x) := by
    intro p hp pa u v eq i hi ip
    have edge : (p,a) ∈ g := e.pre.sublist.subset pa
    have pb := (gi (p,a) edge).1
    obtain ⟨r,gr,_⟩ := split_old eq (ft p pb a)
    have inc := earlier_prefix hf eq edge
    have ui : inside B u := fun z hz => gi z (inc.subset (List.mem_append.mpr (.inl hz)))
    have il := in_old nd (start_in_block ui pb ip) hi
    exact pathMono sub (c p (in_old nd pb hp) pa u r gr i il ip)
  have old {i : Nat} (bi : (b,i) ∈ g++tail) := (List.mem_append.mp bi).resolve_right (ft b hb i)
  refine ⟨l,e.pre.trans ⟨tail,rfl⟩,fun ba => e.rev (old ba),?_,?_⟩
  · intro no i hi area bi
    have ib := (gi _ (old bi)).2.1
    obtain ⟨u,v,p,eq,hp,sel,walk⟩ := area
    obtain ⟨r,gr,_,pl,back⟩ := walk_old gi ft nd eq hp ib walk
    exact e.late (fun p => no (pathMono sub p)) i (in_old nd ib hi)
      ⟨u,r,p,gr,pl,sel,back⟩ (old bi)
  · rcases e.pass with c | ⟨x,hx,z,c⟩
    · exact .inl (cargo c)
    · exact .inr ⟨x,List.mem_append.mpr (.inl hx),zone_more z,cargo c⟩

/-- Padding preserves the six chosen directions. -/
theorem order_extend (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (hf : fresh (g++tail)) (p : (R++L).Perm B) (nd : (D++B).Nodup)
    (pm : [a,b,c,d].Perm R) (ord : Ordered g L a b c d) :
    Ordered (g++tail) (L++D) a b c d := by
  have sub : [a,b,c,d] ⊆ B := fun _ h => p.subset (List.mem_append.mpr (.inl (pm.subset h)))
  have bb : b ∈ B := sub (by simp)
  have cb : c ∈ B := sub (by simp)
  have db : d ∈ B := sub (by simp)
  exact ⟨points_more gi ft hf nd bb ord.ab, points_more gi ft hf nd cb ord.ac,
    points_more gi ft hf nd db ord.ad, points_more gi ft hf nd cb ord.bc,
    points_more gi ft hf nd db ord.bd, points_more gi ft hf nd db ord.cd⟩

end RA.Quad
