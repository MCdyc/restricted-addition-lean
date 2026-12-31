import RestrictedAddition.LeastReach
import RestrictedAddition.TimeNormal

namespace RA

variable {V : List Nat} {es fs : History} {h x v : Nat} {e : Edge}

/-- Exchange a lost operation for the missing pair. Rigidity forces the
shorter history to retain every original path except possibly x to v. -/
theorem ThinPeak.exchange (p : ThinPeak V es h) (hx : x ∈ V) (hv : v ∈ V)
    (ne : x ≠ v) (hit : path x v es) (sub : fs.Sublist es)
    (len : fs.length + 1 = es.length) (free : ¬adj fs x v)
    (nr : ¬path v x fs.reverse) :
    ∀ i ∈ V, ∀ j ∈ V, path i j es → path i j fs ∨ (i = x ∧ j = v) := by
  have hi : inside V fs := fun e he => p.hi _ (sub.subset he)
  have hf : fresh fs := List.Pairwise.sublist sub p.hf
  obtain ⟨g,perm,gi,gf,step⟩ := insert_of_no_reverse hi hf hx hv ne free nr
  have eq : g.length = es.length := perm.length_eq.trans len
  have keep (i j : Nat) (a : path i j g) : path i j es := by
    rcases step i j a with old | ⟨rfl,rfl⟩
    · exact pathMono sub old
    · exact hit
  exact fun i vi j vj a => step i j (p.rigid g gi gf eq keep i vi j vj a)

/-- A unique direct transfer cannot be indispensable to a descending
return for a hidden pair. This includes the case where it is the
oppositely oriented transfer of that same pair. -/
theorem ThinPeak.keep_reverse (p : ThinPeak V es h)
    (hx : x ∈ V) (hv : v ∈ V) (ne : x ≠ v) (hidden : path x v es)
    (free : ¬adj (es.erase e) x v) (he : e ∈ es) (na : (x,v) ∉ es)
    (essential : ¬path e.1 e.2 (es.erase e)) :
    path v x (es.erase e).reverse := by
  apply Classical.byContradiction
  intro nr
  have len : (es.erase e).length + 1 = es.length := by
    rw [List.length_erase_of_mem he]
    have := List.length_pos_of_mem he
    omega
  obtain ⟨l,r,_⟩ := p.hi e he
  have edge : path e.1 e.2 es := pathOfEdge he
  obtain ⟨fx,fy⟩ := (p.exchange hx hv ne hidden List.erase_sublist len free nr
    e.1 l e.2 r edge).resolve_left essential
  have same : e = (x,v) := Prod.ext fx fy
  exact na (same ▸ he)

/-- After deleting the opposite real transfer, the hidden pair must
still admit an ascending or a descending return. -/
theorem ThinPeak.paired_return (p : ThinPeak V es h)
    (back : (v,x) ∈ es) (na : (x,v) ∉ es) (hit : path x v es) :
    path v x (es.erase (v,x)) ∨ path v x (es.erase (v,x)).reverse := by
  obtain ⟨hv,hx,ne⟩ := p.hi _ back
  have nd : es.Nodup := List.Pairwise.imp (fun h => h.1) p.hf
  have free : ¬adj (es.erase (v,x)) x v :=
    fun ab => ab.elim (fun t => na (List.erase_subset t)) nd.not_mem_erase
  by_cases a : path v x (es.erase (v,x))
  · exact .inl a
  · exact .inr (p.keep_reverse hx hv ne.symm hit free back na a)

private theorem pivot_overflow {g : History} (nd : V.Nodup) (h : Nat)
    (sub : ∀ i j, path i j g → path i j es) :
    rowOverflow V g h ≤ rowOverflow V es h := by
  have one (j : Nat) : width V g j ≤ width V es j := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro i hi
    simp only [List.mem_filter,reaches_spec] at hi ⊢
    exact ⟨hi.1,sub i j hi.2⟩
  have many (L : List Nat) :
      (L.map (fun i => width V g i - h)).sum ≤
      (L.map (fun i => width V es i - h)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.sub_le_sub_right (one i) h) ih
  exact many V

/-- Removing a set of operations cannot destroy more descending returns
to a fixed x than the number removed, when each partner already knows x
and the pair is unused after removal. At equality the only allowed
forward losses are those direct replacements. -/
theorem ThinPeak.fan_cut (p : ThinPeak V es h) {W : List Nat}
    (hx : x ∈ V) (nd : W.Nodup) (sub : W ⊆ V)
    (hit : ∀ j ∈ W, path x j es)
    (del : fs.Sublist es) (free : TimeNormal.Unused fs x W)
    (nr : ∀ j ∈ W, ¬path j x fs.reverse) :
    fs.length + W.length ≤ es.length ∧
      (fs.length + W.length = es.length →
       ∀ i ∈ V, ∀ j ∈ V, path i j es → path i j fs ∨ (i = x ∧ j ∈ W)) := by
  have hi : inside V fs := fun e he => p.hi _ (del.subset he)
  have hf : fresh fs := List.Pairwise.sublist del p.hf
  obtain ⟨g,gi,gf,len,step⟩ := TimeNormal.insert hi hf hx nd sub free nr
  have keep (i j : Nat) (a : path i j g) : path i j es := by
    rcases step i j a with old | ⟨rfl,m⟩
    · exact pathMono del old
    · exact hit j m
  constructor
  · have ov := pivot_overflow p.nd h keep
    have best := p.best g h gi gf p.pos
    omega
  · intro eq i vi j vj a
    exact step i j (p.rigid g gi gf (len.trans eq) keep i vi j vj a)

/-- In particular a cut destroying k such returns and a different
forward label must remove at least k + 1 operations. -/
theorem ThinPeak.fan_strict (p : ThinPeak V es h) {W : List Nat}
    (hx : x ∈ V) (nd : W.Nodup) (sub : W ⊆ V)
    (hit : ∀ j ∈ W, path x j es)
    (del : fs.Sublist es) (free : TimeNormal.Unused fs x W)
    (nr : ∀ j ∈ W, ¬path j x fs.reverse)
    {u y : Nat} (hu : u ∈ V) (hy : y ∈ V)
    (old : path u y es) (lost : ¬path u y fs) (other : u ≠ x ∨ y ∉ W) :
    fs.length + W.length < es.length := by
  obtain ⟨le,tight⟩ := p.fan_cut hx nd sub hit del free nr
  refine Nat.lt_of_le_of_ne le (fun eq => ?_)
  have alt := (tight eq u hu y hy old).resolve_left lost
  exact other.elim (fun a => a alt.1) (fun a => a alt.2)

end RA
