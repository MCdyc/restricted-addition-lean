import RestrictedAddition.SideRegions

namespace RA.Side
open Grouped Gate Pair

variable {es l s : History} {L : List Nat} {a b c d t : Nat}

/-- The two groups at a direct edge are kept explicit for the
additional exclusion at the later inputs of b. -/
private theorem duo (base : Loose es L b c) (eq : es = l ++ (b,c)::s)
    (no : ¬path c b es) :
    Duo es L b c (Gate.Early es L b l) (Late es L b l) := by
  have bc : (b,c) ∈ es := by rw [eq]; simp
  have ne : b ≠ c := base.hi _ bc
  have link : Link es L b c l := by
    apply contact_link base (fresh_asymm base.hf ne bc) eq (.inl rfl)
    intro z hz area cz
    have bz : b ≠ z := fun h =>
      (List.nodup_cons.mp base.nd).1 (List.mem_cons_of_mem _ (h.symm ▸ hz))
    apply area_nosend_loose base _ z hz area
    apply base.hc b z hz bz
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path b z ((b,c)::s) from .inr ⟨rfl,pathOfEdge cz⟩)
  have info := Gate.control (L:=L) base (cut_cargo base.hf eq)
  refine ⟨?_,info.2,?_,?_,link.late no⟩
  · intro i hi edge
    by_cases early : (i,b) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · exact fun _ hi ext => crosses base hi ext
  · rintro i hi (h | h) <;> exact area_nosend_loose base _ i hi h

/-- Since b cannot reach d, the transfer c → d precedes b → c.
Every later contact from d would therefore carry c into a region
that cannot receive c. -/
theorem middle (bc : Loose es L b c) (bd : Loose es L b d) (cd : Loose es L c d)
    (eb : (b,c) ∈ es) (ec : (c,d) ∈ es) (cb : ¬path c b es) (dc : ¬path d c es)
    (db : ¬path d b es) (blocked : ¬path b d es) :
    ∃ S T V W, Duo es L b c S T ∧ NoSend L es d T ∧ Duo es L c d V W ∧
      (∀ i ∈ L, Zone es L b i → S i ∨ T i) := by
  obtain ⟨l,s,cut⟩ := List.append_of_mem eb
  obtain ⟨u,v,cut'⟩ := List.append_of_mem ec
  have bb := duo bc cut cb
  have cc := duo cd cut' dc
  have ne : b ≠ c := bc.hi _ eb
  have before : (c,d) ∈ l := by
    rw [cut] at ec
    apply (List.mem_append.mp ec).resolve_right
    intro after
    have later := (List.mem_cons.mp after).resolve_left (by simp [ne.symm])
    apply blocked
    rw [cut]
    exact join_path (pathRefl _ l)
      (show path b d ((b,c)::s) from .inr ⟨rfl,pathOfEdge later⟩)
  refine ⟨_,_,_,_,bb,?_,cc,?_⟩
  · intro i hi ti di
    obtain ⟨j,k,p,eq,_,late,z,hz,tz,dz⟩ := area_cross_loose bd db hi ti di
    have fl : fresh (l ++ (b,c)::s) := cut ▸ bc.hf
    have e : (p,b) ∈ l ++ (b,c)::s := by rw [← cut,eq]; simp
    have send := later_suffix fl (cut.symm.trans eq) ((List.mem_append.mp e).resolve_left late) dz
    have away : c ≠ z := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp bc.nd).2).1 (h.symm ▸ hz)
    apply bb.md z hz tz
    apply bc.hc c z hz away
    rw [cut]
    exact join_path (pathOfEdge before) (pathOfEdge send)
  · rintro i _ ⟨j,k,p,eq,hp,_,walk⟩
    by_cases early : (p,b) ∈ l
    · exact .inl ⟨j,k,p,eq,hp,early,walk⟩
    · exact .inr ⟨j,k,p,eq,hp,early,walk⟩

theorem order_caps (w : Setup es L [a,b,c,d] t) (ch : Chain es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 3 ∧ sends es [a,b,c,d] d ≤ 2 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev ch.ab,rev ch.ac,rev ch.ad,rev ch.bc,rev ch.cd,ch.bd,ch.db,
    ch.ab,ch.ac,ch.ad,ch.bc,ch.cd]

end RA.Side
