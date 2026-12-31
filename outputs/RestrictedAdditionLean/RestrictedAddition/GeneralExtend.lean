import RestrictedAddition.GeneralPoly
import RestrictedAddition.QuadTransitive

namespace RA.General
open Pair Grouped Gate

variable {V L T : List Nat} {es tail : History} {a : Nat}

private theorem split_old {u s : History} {e : Edge}
    (eq : es ++ tail = u ++ e::s) (no : e ∉ tail) :
    ∃ r, es = u ++ e::r ∧ s = r ++ tail := by
  rcases List.append_eq_append_iff.mp eq with ⟨v,_,ev⟩ | ⟨v,gv,ev⟩
  · exact (no (by rw [ev]; simp)).elim
  cases v with
  | nil => exact (no (by rw [← List.nil_append tail,← ev]; simp)).elim
  | cons f v =>
    obtain ⟨rfl,es'⟩ := List.cons.inj ev
    exact ⟨v,gv,es'⟩

/-- A static walk starting in V can visit only old vertices. -/
private theorem walk_old {u s : History} {x p : Nat}
    (gi : inside V es) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (old : ∀ i ∈ V, i ∈ T → i ∈ L)
    (eq : es ++ tail = u ++ (p,a)::s) (hp : p ∈ T)
    (xb : x ∈ V) (walk : Back (induced s T) p x) :
    ∃ r, es = u ++ (p,a)::r ∧ s = r ++ tail ∧ p ∈ L ∧ Back (induced r L) p x := by
  induction walk with
  | here =>
    obtain ⟨r,gr,sr⟩ := split_old eq (ft p xb a)
    exact ⟨r,gr,sr,old p xb hp,.here⟩
  | @prev i j edge _ ih =>
    obtain ⟨ij,m⟩ := List.mem_filter.mp edge
    obtain ⟨il,jl⟩ := of_decide_eq_true m
    have sent : (i,j) ∈ es ++ tail := by
      rw [eq]
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ij))
    have jb := (gi _ ((List.mem_append.mp sent).resolve_right (ft i xb j))).2.1
    obtain ⟨r,gr,sr,pl,back⟩ := ih jb
    rw [sr] at ij
    exact ⟨r,gr,sr,pl,.prev (List.mem_filter.mpr
      ⟨(List.mem_append.mp ij).resolve_right (ft i xb j),
        decide_eq_true ⟨old i xb il,old j jb jl⟩⟩) back⟩

/-- An ordinary vertex can disappear during padding only if isolated.
    A contact zone consists of endpoints of old edges. -/
private theorem zone_more {x : Nat}
    (keep : ∀ e ∈ es, (e.1 ∈ L → e.1 ∈ T) ∧ (e.2 ∈ L → e.2 ∈ T))
    (z : Zone es L a x) : x ∈ T ∧ Zone (es++tail) T a x := by
  obtain ⟨u,v,j,eq,hj,_,walk⟩ := z
  have jt : j ∈ T := (keep (j,a) (by rw [eq]; simp)).1 hj
  change Back (induced v L) j x at walk
  have ext : Back (induced (v++tail) T) j x := by
    induction walk with
    | here => exact .here
    | @prev i y edge _ ih =>
      obtain ⟨e,mem⟩ := List.mem_filter.mp edge
      obtain ⟨il,yl⟩ := of_decide_eq_true mem
      have k := keep (i,y) (by rw [eq]; simp [e])
      exact .prev (List.mem_filter.mpr ⟨List.mem_append.mpr (.inl e),
        decide_eq_true ⟨k.1 il,k.2 yl⟩⟩) ih
  exact ⟨back_mem jt ext,u,v++tail,j,by rw [eq,List.append_assoc,List.cons_append],
    jt,trivial,ext⟩

/-- Padding preserves both the contact and its unconditional exclusion.
    The original prefix works for the new ordinary list. -/
theorem padded {V R L T : List Nat} {es tail : History} {t a b : Nat}
    (nd : V.Nodup) (hi : inside V es) (p : (R++L).Perm V)
    (w : Setup (es++tail) T R t) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (ha : a ∈ R) (hb : b ∈ R) (o : Strong es L a b) : Strong (es++tail) T a b := by
  obtain ⟨l,e,miss⟩ := o
  have sub : es.Sublist (es++tail) := List.sublist_append_left _ _
  have old (i : Nat) (iv : i ∈ V) (it : i ∈ T) : i ∈ L :=
    (List.mem_append.mp (p.symm.subset iv)).resolve_left
      (fun ir => (List.nodup_append.mp w.nd).2.2 i ir i it rfl)
  have take {i : Nat} (all : i ∈ R++T) (il : i ∈ L) : i ∈ T :=
    (List.mem_append.mp all).resolve_left fun ir =>
      (List.nodup_append.mp (p.symm.nodup nd)).2.2 i ir i il rfl
  have keep : ∀ e ∈ es, (e.1 ∈ L → e.1 ∈ T) ∧ (e.2 ∈ L → e.2 ∈ T) :=
    fun e he => ⟨take (w.hi e (sub.subset he)).1,take (w.hi e (sub.subset he)).2.1⟩
  have cargo {x : Nat} (c : Cargo es L a (Parents l a) (Knows es x)) :
      Cargo (es++tail) T a (Parents l a) (Knows (es++tail) x) := by
    intro j hj ja u v eq i it ip
    have edge : (j,a) ∈ es := e.pre.sublist.subset ja
    have jv := (hi (j,a) edge).1
    obtain ⟨r,gr,_⟩ := split_old eq (ft j jv a)
    have ia : path i a es := by
      rw [gr]
      exact join_path ip (pathOfEdge List.mem_cons_self)
    have il := old i (source_mem hi (p.subset (List.mem_append_left L ha)) ia) it
    exact pathMono sub (c j (old j jv hj) ja u r gr i il ip)
  have bv := p.subset (List.mem_append_left L hb)
  have earlier {i : Nat} (bi : (b,i) ∈ es++tail) :=
    (List.mem_append.mp bi).resolve_right (ft b bv i)
  have ban : Miss (es++tail) T a b l := by
    intro i it area bi
    have iv := (hi _ (earlier bi)).2.1
    obtain ⟨u,v,j,eq,hj,sel,walk⟩ := area
    obtain ⟨r,gr,_,jl,back⟩ := walk_old hi ft old eq hj iv walk
    exact miss i (old i iv it) ⟨u,r,j,gr,jl,sel,back⟩ (earlier bi)
  refine ⟨l,⟨e.pre.trans ⟨tail,rfl⟩,fun ba => e.rev (earlier ba),fun _ => ban,?_⟩,ban⟩
  rcases e.pass with c | ⟨x,_,z,c⟩
  · exact .inl (cargo c)
  · obtain ⟨xt,z'⟩ := zone_more (tail:=tail) keep z
    exact .inr ⟨x,xt,z',cargo c⟩

end RA.General

