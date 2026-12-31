import RestrictedAddition.DiagonalRegions

namespace RA.Diagonal
open Grouped Gate Pair

structure BreakAt (es : History) (L : List Nat) (a x : Nat)
    (F : Pred) (l : History) : Prop where
  pre : List.IsPrefix l es
  send : Cargo es L a (Parents l a) F
  ban : NoSend L es x (Late es L a l)

theorem at_send {es : History} {L : List Nat} {a x : Nat} (base : Loose es L a x)
    (ax : (a,x) ∈ es) (nx : ¬path x a es) : ∃ l, BreakAt es L a x (Knows es x) l := by
  obtain ⟨l,s,eq⟩ := List.append_of_mem ax
  have atx : AtTime es L a x l := ⟨x,s,eq,.inl rfl⟩
  have link := atx.link base (fun h => nx (pathOfEdge h))
  exact ⟨l,link.pre,cut_cargo base.hf eq,link.late nx⟩

/-- Choose the same target cone at C for every ordinary label that
passes the virtual cut, including those from the boundary of an A cone. -/
private theorem at_virtual {es : History} {L : List Nat} {a c d : Nat}
    (cd : Loose es L c d) (edge : (c,d) ∈ es) (dc : ¬path d c es)
    (ca : ¬path c a es) (yes : Points es L a c) :
    ∃ (z : Bool) (V W : Pred) (l : History), Side.Duo es L c d V W ∧
      BreakAt es L a c (Carry es c d z V W) l := by
  obtain ⟨cut,tc⟩ := at_send cd edge dc
  let V := Gate.Early es L c cut
  let W := Late es L c cut
  have ctrl := control cd tc.send
  have duo : Side.Duo es L c d V W := by
    refine ⟨?_,ctrl.2,?_,?_,tc.ban⟩
    · intro i hi e
      by_cases h : (i,c) ∈ cut
      · exact .inl (ctrl.1 i hi e h)
      · exact .inr ⟨area_parents hi h e,pathOfEdge e⟩
    · exact fun _ hi ext => crosses cd hi ext
    · rintro i hi (h|h) <;> exact area_nosend_loose cd _ i hi h
  obtain ⟨l,link⟩ := yes
  rcases link.pass with direct | ⟨x,hx,zone,pass⟩
  · refine ⟨false,V,W,l,duo,link.pre,?_,link.late ca⟩
    intro p hp sel u v eq i hi ip
    exact Or.inr (direct p hp sel u v eq i hi ip)
  by_cases early : V x
  · refine ⟨true,V,W,l,duo,link.pre,?_,link.late ca⟩
    intro p hp sel u v eq i hi ip
    rcases enter cd.hc hx early (pass p hp sel u v eq i hi ip) with mem | ext
    · exact Or.inl mem
    · exact Or.inr (duo.ev i hi ext)
  · have late : W x := by
      obtain ⟨u,v,p,e,hp,_,walk⟩ := zone
      exact ⟨u,v,p,e,hp,fun h => early ⟨u,v,p,e,hp,h,walk⟩,walk⟩
    refine ⟨false,V,W,l,duo,link.pre,?_,link.late ca⟩
    intro p hp sel u v eq i hi ip
    rcases enter cd.hc hx late (pass p hp sel u v eq i hi ip) with mem | ext
    · exact Or.inl mem
    · exact Or.inr (duo.ew i hi ext)

theorem sort_times {es lb lc ld : History} {L : List Nat} {a b c d : Nat}
    {FB FC FD : Pred}
    (B : BreakAt es L a b FB lb) (C : BreakAt es L a c FC lc) (D : BreakAt es L a d FD ld) :
    ∃ (f : Side.Order) (x y z : History),
      BreakAt es L a (f.first b c d) (firstPred f FB FC FD) x ∧
      BreakAt es L a (f.second b c d) (second f FB FC FD) y ∧
      BreakAt es L a (f.third b c d) (third f FB FC FD) z ∧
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

theorem reorder {f : Side.Order} {b c d : Pred} {i : Nat}
    (x : firstPred f b c d i) (y : second f b c d i) (z : third f b c d i) :
    b i ∧ c i ∧ d i := by
  cases f <;> simp only [firstPred,second,third] at x y z <;> grind

private theorem split_first {es : History} {L : List Nat} {a b c d t : Nat}
    {V W : Pred} {flag : Bool} {lc : History}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Cross.Shape es a b c d)
    (cc : BreakAt es L a c (Carry es c d flag V W) lc) :
    ∃ (f : Side.Order) (P Q R U : Pred), Four es L a b c d f flag P Q R U V W := by
  have loose (v) (hv : v ∈ [b,c,d]) : Loose es L a v := by
    have sub : (v::L).Sublist ([b,c,d]++L) := (List.singleton_sublist.mpr hv).append_right L
    exact ⟨fun _ h => (w.hi _ h).2.2,w.hf,(sub.cons_cons a).nodup w.nd,w.ho,w.hc⟩
  have make {v} (hv : v ∈ [b,c,d]) (edge : (a,v) ∈ es) : ∃ l, BreakAt es L a v (Knows es v) l := by
    have ne : a ≠ v := (w.hi _ edge).2.2
    exact at_send (loose v hv) edge (fun p => fresh_asymm w.hf ne edge
      (cl v (List.mem_cons_of_mem _ hv) a (by simp) ne.symm p))
  obtain ⟨lb,bb⟩ := make (by simp) ch.ab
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
  have cp : Control es L a I (fun i => Knows es b i ∧ Carry es c d flag V W i ∧ Knows es d i) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact reorder (f:=f) (b:=Knows es b) (c:=Carry es c d flag V W) (d:=Knows es d)
      (A.send p hp h u v eq i hi ip) (B.send p hp (xy h) u v eq i hi ip)
      (C.send p hp (yz (xy h)) u v eq i hi ip)
  have cq : Control es L a J (fun i =>
      second f (Knows es b) (Carry es c d flag V W) (Knows es d) i ∧
      third f (Knows es b) (Carry es c d flag V W) (Knows es d) i) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact ⟨B.send p hp h.2 u v eq i hi ip, C.send p hp (yz h.2) u v eq i hi ip⟩
  have cr : Control es L a K (third f (Knows es b) (Carry es c d flag V W) (Knows es d)) := by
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

/-- The diagonal A → C admits a virtual cut. The reverse D → B
contact is forced and reaches the early B cone. -/
theorem build {es : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Cross.Shape es a b c d) (yes : Points es L a c) (rev : ¬Points es L b d) :
    ∃ (f : Side.Order) (z : Bool) (P Q R U S T V W X Y : Pred),
      Four es L a b c d f z P Q R U V W ∧ Side.Duo es L b c S T ∧ NoSend L es d T ∧
      Side.Duo es L c d V W ∧ Side.Last es L b c d S X Y := by
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have bc := Outer.loose w hb hc nd.2.1.1
  have bd := Outer.loose w hb hd nd.2.1.2
  have cd := Outer.loose w hc hd nd.2.2
  have cb := Outer.no_back w cl hb hc ch.bc
  have dc := Outer.no_back w cl hc hd ch.cd
  have nb : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have nd' : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  have ca : ¬path c a es := fun p => ch.ca (cl c hc a (by simp) (Ne.symm nd.1.2.1) p)
  obtain ⟨z,V,W,lc,cc,cut⟩ := at_virtual cd ch.cd dc ca yes
  obtain ⟨f,P,Q,R,U,aa⟩ := split_first w cl ch cut
  obtain ⟨S,T,_,_,bb,no,_,all⟩ := Side.middle bc bd cd ch.bc ch.cd cb dc nd' nb
  obtain ⟨X,Y,dd⟩ := Side.last bd ch.bd ch.db nb bb no all rev
  exact ⟨f,z,P,Q,R,U,S,T,V,W,X,Y,aa,bb,no,cc,dd⟩

end RA.Diagonal
