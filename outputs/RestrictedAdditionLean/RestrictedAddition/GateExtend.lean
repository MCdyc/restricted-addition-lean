import RestrictedAddition.GateStrict
import RestrictedAddition.AttachBlock

namespace RA.Gate
open Pair Grouped

variable {g tail : History} {B L D : List Nat} {a b : Nat}

/-- The tail cannot continue a time-respecting path from the old block. -/
theorem restrict_path (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (ha : a ∈ B) (p : path a b (g++tail)) : path a b g := by
  induction g generalizing a with
  | nil =>
    change path a b tail at p
    clear gi
    induction tail with
    | nil => exact p
    | cons e s ih =>
      rcases p with p | ⟨eq,_⟩
      · exact ih (fun i h j z => ft i h j (List.mem_cons_of_mem e z)) p
      · exact (ft a ha e.2 (List.mem_cons.mpr (.inl (Prod.ext eq rfl)))).elim
  | cons e s ih =>
    have ins : inside B s := fun z hz => gi z (List.mem_cons_of_mem e hz)
    rcases p with p | ⟨eq,p⟩
    · exact .inl (ih ins ha p)
    · exact .inr ⟨eq,ih ins (gi _ List.mem_cons_self).2.1 p⟩

private theorem old_split {u v : History} {e : Edge}
    (eq : g++tail = u ++ e::v) (no : e ∉ tail) :
    ∃ s, g = u ++ e::s ∧ v = s++tail := by
  induction u generalizing g with
  | nil =>
    cases g with
    | nil =>
      rw [List.nil_append] at eq
      exact (no (by rw [eq]; simp)).elim
    | cons x s =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
      exact ⟨s,by rw [eq.1]; rfl,eq.2.symm⟩
  | cons x u ih =>
    cases g with
    | nil =>
      rw [List.nil_append] at eq
      exact (no (by rw [eq]; simp)).elim
    | cons y s =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨r,er,ev⟩ := ih eq.2
      exact ⟨r,by rw [eq.1,er]; rfl,ev⟩

private theorem old_member {i : Nat} (nd : (D++B).Nodup)
    (hi : i ∈ B) (h : i ∈ L++D) : i ∈ L :=
  (List.mem_append.mp h).resolve_right (fun hd => (List.nodup_append.mp nd).2.2 i hd i hi rfl)

/-- A static walk starting in B can only use old edges. -/
private theorem old_back {s r : History} {x p : Nat}
    (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (nd : (D++B).Nodup) (inc : s ⊆ g++tail)
    (keep : ∀ i ∈ B, ∀ j, (i,j) ∈ s → (i,j) ∈ r)
    (hx : x ∈ B) (walk : Back (induced s (L++D)) p x) :
    p ∈ B ∧ Back (induced r L) p x := by
  induction walk with
  | here => exact ⟨hx,.here⟩
  | @prev i j e _ ih =>
    obtain ⟨ij,ok⟩ := List.mem_filter.mp e
    obtain ⟨ix,jx⟩ := of_decide_eq_true ok
    have old : (i,j) ∈ g := (List.mem_append.mp (inc ij)).resolve_right (ft i hx j)
    have hj : j ∈ B := (gi _ old).2.1
    obtain ⟨hp,w⟩ := ih hj
    have edge : (i,j) ∈ induced r L := List.mem_filter.mpr
      ⟨keep i hx j ij,decide_eq_true ⟨old_member nd hx ix,old_member nd hj jx⟩⟩
    exact ⟨hp,.prev edge w⟩

private theorem old_area {x : Nat} {I : Pred}
    (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (nd : (D++B).Nodup) (hx : x ∈ B)
    (area : Area (g++tail) (L++D) a I x) : Area g L a I x := by
  obtain ⟨u,v,p,eq,hp,hI,walk⟩ := area
  change Back (induced v (L++D)) p x at walk
  have inc : v ⊆ g++tail := by
    rw [eq]
    exact fun _ z => List.mem_append.mpr (.inr (List.mem_cons_of_mem _ z))
  have pb := (old_back (r:=v) gi ft nd inc (fun _ _ _ h => h) hx walk).1
  obtain ⟨s,cut,ev⟩ := old_split eq (ft p pb a)
  have keep (i : Nat) (hi : i ∈ B) (j : Nat) (e : (i,j) ∈ v) : (i,j) ∈ s := by
    rw [ev] at e
    exact (List.mem_append.mp e).resolve_right (ft i hi j)
  exact ⟨u,s,p,cut,old_member nd pb hp,hI,(old_back gi ft nd inc keep hx walk).2⟩

private theorem enlarge_area {x : Nat} {I : Pred} (area : Area g L a I x) :
    Area (g++tail) (L++D) a I x := by
  obtain ⟨u,v,p,eq,hp,hI,walk⟩ := area
  refine ⟨u,v++tail,p,by rw [eq,List.append_assoc,List.cons_append],
    List.mem_append.mpr (.inl hp),hI,?_⟩
  change Back (induced v L) p x at walk
  change Back (induced (v++tail) (L++D)) p x
  induction walk with
  | here => exact .here
  | prev e _ ih =>
    obtain ⟨ij,ok⟩ := List.mem_filter.mp e
    obtain ⟨ix,jx⟩ := of_decide_eq_true ok
    exact .prev (List.mem_filter.mpr ⟨List.mem_append.mpr (.inl ij),
      decide_eq_true ⟨List.mem_append.mpr (.inl ix),List.mem_append.mpr (.inl jx)⟩⟩) ih

private theorem origin {x : Nat} (gi : inside B g) (ha : a ∈ B) (p : path x a g) : x ∈ B := by
  induction g with
  | nil => exact (show x = a from p).symm ▸ ha
  | cons e s ih =>
    rcases p with p | ⟨rfl,_⟩
    · exact ih (fun z hz => gi z (List.mem_cons_of_mem e hz)) p
    · exact (gi _ List.mem_cons_self).1

private theorem enlarge_cargo {l : History} {x : Nat}
    (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail) (hf : fresh (g++tail))
    (nd : (D++B).Nodup) (ha : a ∈ B) (pre : List.IsPrefix l g)
    (c : Cargo g L a (Parents l a) (Knows g x)) :
    Cargo (g++tail) (L++D) a (Parents l a) (Knows (g++tail) x) := by
  intro p hp pa u v eq i hi ip
  have edge : (p,a) ∈ g := pre.sublist.subset pa
  have pb : p ∈ B := (gi _ edge).1
  obtain ⟨s,cut,_⟩ := old_split eq (ft p pb a)
  have inc := earlier_prefix hf eq edge
  have ia : path i a g := pathMono inc (join_path ip (pathOfEdge List.mem_cons_self))
  have il := old_member nd (origin gi ha ia) hi
  exact pathMono (List.sublist_append_left _ _) (c p (old_member nd pb hp) pa u s cut i il ip)

/-- Padding adds ordinary vertices, but no new outgoing operation from any
old vertex. The same prefix witnesses the strict arrow after padding. -/
theorem arrow_extend (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (hf : fresh (g++tail)) (sub : L ⊆ B) (nd : (D++B).Nodup)
    (ha : a ∈ B) (hb : b ∈ B) (ab : Arrow g L a b) :
    Arrow (g++tail) (L++D) a b := by
  obtain ⟨l,link,strict,pass⟩ := ab
  have gs : g.Sublist (g++tail) := List.sublist_append_left _ _
  have old {i : Nat} (bi : (b,i) ∈ g++tail) : (b,i) ∈ g :=
    (List.mem_append.mp bi).resolve_right (ft b hb i)
  refine ⟨l,⟨link.pre.trans ⟨tail,rfl⟩,fun ba => link.rev (old ba),?_,?_⟩,?_,?_⟩
  · intro no i hi area bi
    have ib : i ∈ B := (gi _ (old bi)).2.1
    exact link.late (fun p => no (pathMono gs p)) i (old_member nd ib hi)
      (old_area gi ft nd ib area) (old bi)
  · rcases link.pass with c | ⟨x,hx,z,c⟩
    · exact .inl (enlarge_cargo gi ft hf nd ha link.pre c)
    · exact .inr ⟨x,List.mem_append.mpr (.inl hx),enlarge_area z,
        enlarge_cargo gi ft hf nd ha link.pre c⟩
  · intro p _ late u v e i hi area bi
    have ib : i ∈ B := (gi _ (old bi)).2.1
    have proj := old_area gi ft nd ib area
    have pl : p ∈ L := by
      obtain ⟨_,_,q,_,ql,eq,_⟩ := proj
      exact (show q = p from eq) ▸ ql
    obtain ⟨s,cut,_⟩ := old_split e (ft p (sub pl) a)
    exact strict p pl late u s cut i (old_member nd ib hi) proj (old bi)
  · rcases pass with f | ⟨x,hx,z,f⟩
    · exact .inl fun i ne ip => pathMono gs (f i ne ip)
    · exact .inr ⟨x,List.mem_append.mpr (.inl hx),enlarge_area z,
        fun i ne ip => pathMono gs (f i ne ip)⟩

end RA.Gate

