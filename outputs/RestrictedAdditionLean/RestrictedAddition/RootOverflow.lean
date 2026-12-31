import RestrictedAddition.RootOrder

namespace RA.General.RootOrder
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


/-- An added source cannot create a new obligation for an old sender:
the witness of a contact can be followed back through the old history. -/
theorem padded {V R L T : List Nat} {es tail : History} {t a b : Nat}
    (nd : V.Nodup) (hi : inside V es) (p : (R++L).Perm V)
    (w : Setup (es++tail) T R t) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (ha : a ∈ R) (hb : b ∈ R) (o : Handles es L a b) : Handles (es++tail) T a b := by
  have sub : es.Sublist (es++tail) := List.sublist_append_left _ _
  have old (i : Nat) (iv : i ∈ V) (it : i ∈ T) : i ∈ L :=
    (List.mem_append.mp (p.symm.subset iv)).resolve_left
      (fun ir => (List.nodup_append.mp w.nd).2.2 i ir i it rfl)
  have take {i : Nat} (all : i ∈ R++T) (il : i ∈ L) : i ∈ T :=
    (List.mem_append.mp all).resolve_left fun ir =>
      (List.nodup_append.mp (p.symm.nodup nd)).2.2 i ir i il rfl
  have keep : ∀ e ∈ es, (e.1 ∈ L → e.1 ∈ T) ∧ (e.2 ∈ L → e.2 ∈ T) :=
    fun e he => ⟨take (w.hi e (sub.subset he)).1,take (w.hi e (sub.subset he)).2.1⟩
  intro j jt _
  by_cases ban : NoSend T (es++tail) b (Root (es++tail) T a j)
  · exact .inr ban
  left
  have hit : ∃ i ∈ T, Root (es++tail) T a j i ∧ (b,i) ∈ es++tail := by
    apply Classical.byContradiction
    exact fun no => ban fun i it z bi => no ⟨i,it,z,bi⟩
  obtain ⟨i,it,⟨u,v,k,eq,kt,kj,walk⟩,bi⟩ := hit
  change k = j at kj
  subst k
  have be := (List.mem_append.mp bi).resolve_right (ft b (p.subset (List.mem_append_left L hb)) i)
  have iv := (hi _ be).2.1
  obtain ⟨r,gr,_,jl,back⟩ := walk_old hi ft old eq jt iv walk
  have edge : (j,a) ∈ es := by rw [gr]; simp
  have cargo {x : Nat} (c : Cargo es L a (fun k => k=j) (Knows es x)) :
      Cargo (es++tail) T a (fun k => k=j) (Knows (es++tail) x) := by
    intro k _ kj U Q eq' z zt zp
    change k = j at kj
    subst k
    obtain ⟨q,gq,_⟩ := split_old eq' (ft _ (hi _ edge).1 a)
    have za : path z a es := by
      rw [gq]
      exact join_path zp (pathOfEdge List.mem_cons_self)
    have zl := old z (source_mem hi (p.subset (List.mem_append_left L ha)) za) zt
    exact pathMono sub (c j jl rfl U q gq z zl zp)
  rcases o j jl edge with (c|⟨x,_,zone,c⟩)|miss
  · exact .inl (cargo c)
  · obtain ⟨xt,z'⟩ := zone_more (tail:=tail) keep zone
    exact .inr ⟨x,xt,z',cargo c⟩
  · exact (miss i (old i iv it) ⟨u,r,j,gr,jl,rfl,back⟩ be).elim

variable {R : List Nat} {h : Nat}

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (links : RootOrder es L R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  have big := (sparse_of_overflow (k:=0) nd hi hf pos p hc bad).four
  obtain ⟨_,T,t,w,small,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  have tr : RootOrder (es++tail) T R := by
    constructor
    · intro v hv
      have eq : sends (es++tail) R v = sends es R v := by
        unfold sends
        congr 1
        apply List.filter_congr
        intro x hx
        simp [ft x (p.subset (List.mem_append_left L hx)) v]
      rw [eq]
      exact links.caps v hv
    · intro x hx y hy lt
      exact padded nd hi p w ft hx hy (links.links x hx y hy lt)
  have main := score w (by omega) tr
  have roomBound := room_finish w small
  rw [List.map_append,List.sum_append] at cost
  omega


theorem uniform {n : Nat} (hi : inside (List.range n) es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm (List.range n)) (hc : CleanRows es L)
    (hr : RowBound n h es) (links : RootOrder es L R) : es.length ≤ unitBound n h :=
  Quad.use_rows hi hr (overflow List.nodup_range hi hf pos p hc links)

end RA.General.RootOrder
