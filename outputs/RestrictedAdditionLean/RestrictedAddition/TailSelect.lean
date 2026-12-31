import RestrictedAddition.TailRegions

namespace RA.Tail
open Pair Grouped Gate

variable {es k s l : History} {L : List Nat} {a b c d t : Nat}

theorem as_points {u : History} (h : Contact es L a b u) (ba : (b,a) ∉ es) :
    Points es L a b := by
  refine ⟨u,h.pre,ba,fun _ => h.ban,?_⟩
  rcases h.via with none | ⟨x,hx,zone,_,send⟩
  · exact .inl (fun p hp sel => (none p hp sel).elim)
  · exact .inr ⟨x,hx,zone,send⟩

/-- For the two absent pairs, retain a concrete contact, or an empty
    prefix when the opposite row sends nothing into the relevant zone. -/
theorem total (ab : Loose es L a b) (ba : Loose es L b a)
    (nab : ¬path a b es) (nba : ¬path b a es) :
    (∃ u, Contact es L a b u) ∨ (∃ v, Contact es L b a v) := by
  let test := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Zone es L b e.2) ∨ (e.1 = b ∧ Zone es L a e.2))
  rcases last_match test es with none | ⟨u,v,⟨q,x⟩,cut,⟨hx,h⟩,last⟩
  · refine .inl ⟨[],⟨es,rfl⟩,?_,.inl (by simp)⟩
    intro i hi ar bi
    exact none _ bi ⟨hi,.inr ⟨rfl,area_mono (fun _ _ => trivial) ar⟩⟩
  change q = a ∧ Zone es L b x ∨ q = b ∧ Zone es L a x at h
  rcases h with ⟨rfl,zb⟩ | ⟨rfl,za⟩
  · have link := contact_link ab (fun e => nba (pathOfEdge e)) cut (.inr ⟨hx,zb⟩)
      (fun i hi ar bi => last _ bi ⟨hi,.inr ⟨rfl,ar⟩⟩)
    exact .inl ⟨u,link.pre,link.late nba,.inr ⟨x,hx,zb,by rw [cut]; simp,cut_cargo ab.hf cut⟩⟩
  · have link := contact_link ba (fun e => nab (pathOfEdge e)) cut (.inr ⟨hx,za⟩)
      (fun i hi ar ai => last _ ai ⟨hi,.inl ⟨rfl,ar⟩⟩)
    exact .inr ⟨u,link.pre,link.late nab,.inr ⟨x,hx,za,by rw [cut]; simp,cut_cargo ba.hf cut⟩⟩

/-- A contact with a late cone forces some contact in the suffix
    following that cut, since its root input is in the suffix. -/
private theorem after_cut (ab : Loose es L a b) (nba : ¬path b a es)
    {v : History} (cut : es = l ++ v) {i : Nat} (hi : i ∈ L)
    (late : Late es L a l i) (bi : (b,i) ∈ es) :
    ∃ z ∈ L, Late es L a l z ∧ (b,z) ∈ v := by
  obtain ⟨u,r,p,root,_,np,z,hz,area,bz⟩ := area_cross_loose ab nba hi late bi
  have fl : fresh (l ++ v) := cut ▸ ab.hf
  have mem : (p,a) ∈ l ++ v := by rw [← cut,root]; simp
  exact ⟨z,hz,area,later_suffix fl (cut.symm.trans root)
    ((List.mem_append.mp mem).resolve_left np) bz⟩

/-- Choose the last D contact with a late B cone after B → C.
    Any subsequent B contact would give an admissible B → D cut. -/
private theorem high (bd : Loose es L b d) (db : Loose es L d b)
    (dc : Loose es L d c) (bc : Loose es L b c)
    (nbd : ¬path b d es) (ndb : ¬path d b es) (ncd : ¬path c d es)
    (eq : es = k ++ (b,c)::s) (no : ¬∃ u, Contact es L b d u)
    (hit : ¬NoSend L es d (Late es L b k)) :
    ∃ v, HighContact es L b c d k v := by
  have ne : d ≠ b := fun e => (List.nodup_cons.mp db.nd).1 (List.mem_cons.mpr (.inl e))
  let test := fun e : Edge => e.1 = d ∧ e.2 ∈ L ∧ Late es L b k e.2
  rcases last_match test s with none | ⟨r,t,⟨q,x⟩,e,h,last⟩
  · apply False.elim ∘ hit
    intro i hi late di
    obtain ⟨z,hz,area,dz⟩ := after_cut bd ndb eq hi late di
    exact none _ ((List.mem_cons.mp dz).resolve_left (by simp [ne])) ⟨rfl,hz,area⟩
  obtain ⟨qd,hx,late⟩ : q = d ∧ x ∈ L ∧ Late es L b k x := h
  subst q
  let v := k ++ (b,c)::r
  have cut : es = v ++ (d,x)::t := by simp [eq,e,v]
  have none : NoSend L t b (Zone es L d) := by
    intro i hi ar bi
    obtain ⟨u,w,split⟩ := List.append_of_mem bi
    let j := v ++ (d,x)::u
    have c2 : es = j ++ (b,i)::w := by simp [cut,split,j]
    apply no
    refine ⟨j,⟨_,c2.symm⟩,?_,.inr ⟨i,hi,ar,by rw [c2]; simp,cut_cargo bd.hf c2⟩⟩
    intro y hy area dy
    obtain ⟨z,hz,area',dz⟩ := after_cut bd ndb c2 hy area dy
    have sub : k ⊆ j := fun _ m =>
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m)))
    apply last (d,z) (by rw [split]; exact List.mem_append.mpr (.inr dz))
    exact ⟨rfl,hz,area_mono (I:=fun p => (p,b) ∉ j) (fun _ a h => a (sub h)) area'⟩
  have zone : Zone es L b x := area_mono (fun _ _ => trivial) late
  have link := contact_link db (fun e => nbd (pathOfEdge e)) cut (.inr ⟨hx,zone⟩) none
  have ban := link.late nbd
  refine ⟨v,link.pre,ban,?_,x,hx,late,by rw [cut]; simp,cut_cargo db.hf cut⟩
  intro i hi area ci
  obtain ⟨z,hz,area',cz⟩ := after_cut dc ncd cut hi area ci
  have away : b ≠ z := fun e => (List.nodup_cons.mp bc.nd).1
    (List.mem_cons_of_mem _ (e.symm ▸ hz))
  apply ban z hz area'
  apply bc.hc b z hz away
  rw [cut]
  exact join_path (pathOfEdge (show (b,c) ∈ v by simp [v])) (pathOfEdge cz)

theorem select (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (eq : es = k ++ (b,c)::s) :
    (Points es L d b ∧ Points es L d c) ∨
    ((∃ u, Contact es L b d u) ∧ (∃ v, Contact es L c d v)) ∨
    ((∃ u, Contact es L b d u) ∧ (∃ v, Contact es L d c v)) ∨
    ((∃ u, Contact es L c d u) ∧
      ((NoSend L es d (Late es L b k) ∧ ∃ v, Contact es L d b v) ∨
       (∃ v, HighContact es L b c d k v))) := by
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have bd := Outer.loose w hb hd nd.2.1.2
  have db := Outer.loose w hd hb (Ne.symm nd.2.1.2)
  have cd := Outer.loose w hc hd nd.2.2
  have dc := Outer.loose w hd hc (Ne.symm nd.2.2)
  have bc := Outer.loose w hb hc nd.2.1.1
  have nbd : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have ndb : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  have ncd : ¬path c d es := fun p => ch.cd (cl c hc d hd nd.2.2 p)
  have ndc : ¬path d c es := fun p => ch.dc (cl d hd c hc (Ne.symm nd.2.2) p)
  by_cases first : ∃ u, Contact es L b d u
  · rcases total cd dc ncd ndc with left | right
    · exact .inr (.inl ⟨first,left⟩)
    · exact .inr (.inr (.inl ⟨first,right⟩))
  have other := (total bd db nbd ndb).resolve_left first
  by_cases next : ∃ u, Contact es L c d u
  · refine .inr (.inr (.inr ⟨next,?_⟩))
    by_cases away : NoSend L es d (Late es L b k)
    · exact .inl ⟨away,other⟩
    · exact .inr (high bd db dc bc nbd ndb ncd eq first away)
  · obtain ⟨_,x⟩ := other
    obtain ⟨_,y⟩ := (total cd dc ncd ndc).resolve_left next
    exact .inl ⟨as_points x ch.bd,as_points y ch.cd⟩

end RA.Tail
