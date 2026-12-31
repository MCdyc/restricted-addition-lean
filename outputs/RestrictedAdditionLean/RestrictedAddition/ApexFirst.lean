import RestrictedAddition.ApexRegions

namespace RA.Apex
open Grouped Gate Pair Side

private structure BreakAt (es : History) (L : List Nat) (a x : Nat) (l : History) : Prop where
  pre : List.IsPrefix l es
  send : Cargo es L a (Parents l a) (Knows es x)
  ban : NoSend L es x (Late es L a l)

private theorem at_send {es : History} {L : List Nat} {a x : Nat} (base : Loose es L a x)
    (ax : (a,x) ∈ es) (nx : ¬path x a es) : ∃ l, BreakAt es L a x l := by
  obtain ⟨l,s,eq⟩ := List.append_of_mem ax
  have atx : AtTime es L a x l := ⟨x,s,eq,.inl rfl⟩
  have link := atx.link base (fun h => nx (pathOfEdge h))
  exact ⟨l,link.pre,cut_cargo base.hf eq,link.late nx⟩

private theorem sort_times {es lb lc ld : History} {L : List Nat} {a b c d : Nat}
    (B : BreakAt es L a b lb) (C : BreakAt es L a c lc) (D : BreakAt es L a d ld) :
    ∃ (f : Order) (x y z : History), BreakAt es L a (f.first b c d) x ∧
      BreakAt es L a (f.second b c d) y ∧ BreakAt es L a (f.third b c d) z ∧
      x ⊆ y ∧ y ⊆ z := by
  rcases List.prefix_or_prefix_of_prefix B.pre C.pre with bc|cb
  · rcases List.prefix_or_prefix_of_prefix C.pre D.pre with cd|dc
    · exact ⟨.bcd,lb,lc,ld,B,C,D,bc.subset,cd.subset⟩
    rcases List.prefix_or_prefix_of_prefix B.pre D.pre with bd|db
    · exact ⟨.bdc,lb,ld,lc,B,D,C,bd.subset,dc.subset⟩
    · exact ⟨.dbc,ld,lb,lc,D,B,C,db.subset,bc.subset⟩
  · rcases List.prefix_or_prefix_of_prefix B.pre D.pre with bd|db
    · exact ⟨.cbd,lc,lb,ld,C,B,D,cb.subset,bd.subset⟩
    rcases List.prefix_or_prefix_of_prefix C.pre D.pre with cd|dc
    · exact ⟨.cdb,lc,ld,lb,C,D,B,cd.subset,db.subset⟩
    · exact ⟨.dcb,ld,lc,lb,D,C,B,dc.subset,cb.subset⟩

private theorem reorder {es : History} {f : Order} {i b c d : Nat}
    (x : path i (f.first b c d) es) (y : path i (f.second b c d) es)
    (z : path i (f.third b c d) es) :
    path i b es ∧ path i c es ∧ path i d es := by
  cases f <;> simp only [Order.first, Order.second, Order.third] at x y z <;> grind

/-- The three transfers from a cut its ordinary inputs into four successive regions. -/
theorem first {es : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    ∃ (f : Order) (P Q R U : Pred), Four es L a b c d f P Q R U := by
  have loose (v) (hv : v ∈ [b,c,d]) : Loose es L a v := by
    have sub : (v::L).Sublist ([b,c,d]++L) := (List.singleton_sublist.mpr hv).append_right L
    exact ⟨fun _ h => (w.hi _ h).2.2,w.hf,(sub.cons_cons a).nodup w.nd,w.ho,w.hc⟩
  have make {v} (hv : v ∈ [b,c,d]) (edge : (a,v) ∈ es) : ∃ l, BreakAt es L a v l := by
    have ne : a ≠ v := (w.hi _ edge).2.2
    exact at_send (loose v hv) edge (fun p => fresh_asymm w.hf ne edge
      (cl v (List.mem_cons_of_mem _ hv) a (by simp) ne.symm p))
  obtain ⟨lb,bb⟩ := make (by simp) ch.ab
  obtain ⟨lc,cc⟩ := make (by simp) ch.ac
  obtain ⟨ld,dd⟩ := make (by simp) ch.ad
  obtain ⟨f,x,y,z,A,B,C,xy,yz⟩ := sort_times bb cc dd
  have lab := loose b (by simp)
  let I : Pred := Parents x a
  let J : Pred := fun p => (p,a) ∉ x ∧ (p,a) ∈ y
  let K : Pred := fun p => (p,a) ∉ y ∧ (p,a) ∈ z
  let P := Area es L a I
  let Q := Area es L a J
  let R := Area es L a K
  let U := Late es L a z
  have cp : Control es L a I (fun i => path i b es ∧ path i c es ∧ path i d es) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact reorder (f:=f) (A.send p hp h u v eq i hi ip) (B.send p hp (xy h) u v eq i hi ip)
      (C.send p hp (yz (xy h)) u v eq i hi ip)
  have cq : Control es L a J (fun i => path i (f.second b c d) es ∧ path i (f.third b c d) es) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact ⟨B.send p hp h.2 u v eq i hi ip, C.send p hp (yz h.2) u v eq i hi ip⟩
  have cr : Control es L a K (Knows es (f.third b c d)) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact C.send p hp h.2 u v eq i hi ip
  refine ⟨f,P,Q,R,U,?_,cp.2,cq.2,cr.2,fun _ => crosses lab,?_,?_,?_,C.ban⟩
  · intro i hi e
    by_cases hx : (i,a) ∈ x
    · exact .inl (cp.1 i hi e hx)
    by_cases hy : (i,a) ∈ y
    · exact .inr (.inl (cq.1 i hi e ⟨hx,hy⟩))
    by_cases hz : (i,a) ∈ z
    · exact .inr (.inr (.inl (cr.1 i hi e ⟨hy,hz⟩)))
    · exact .inr (.inr (.inr ⟨area_parents hi hz e,pathOfEdge e⟩))
  · rintro i hi (h|h|h|h) <;> exact area_nosend_loose lab _ i hi h
  · intro i hi h
    apply A.ban i hi
    rcases h with q|r|u
    · exact area_mono (I:=J) (fun _ h => h.1) q
    · exact area_mono (I:=K) (fun _ h e => h.1 (xy e)) r
    · exact area_mono (I:=fun p => (p,a) ∉ z) (fun _ h e => h (yz (xy e))) u
  · intro i hi h
    apply B.ban i hi
    rcases h with r|u
    · exact area_mono (I:=K) (fun _ h => h.1) r
    · exact area_mono (I:=fun p => (p,a) ∉ z) (fun _ h e => h (yz e)) u

end RA.Apex
