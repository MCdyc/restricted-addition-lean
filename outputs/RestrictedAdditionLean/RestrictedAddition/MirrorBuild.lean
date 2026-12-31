import RestrictedAddition.MirrorRegions
import RestrictedAddition.ReflexRegions

namespace RA.Mirror
open Grouped Gate Pair Diagonal

variable {es : History} {L : List Nat} {a b c d t : Nat}

/-- Use the same early and late D regions that control the contact out of C. -/
private theorem virtual_cut {X Y : Pred}
    (db : Loose es L d b) (dd : Side.Duo es L d b X Y)
    (cover : ∀ i ∈ L, Zone es L d i → X i ∨ Y i)
    (da : ¬path d a es) (yes : Points es L a d) :
    ∃ (z : Bool) (l : History), BreakAt es L a d (Carry es d b z X Y) l := by
  obtain ⟨l,link⟩ := yes
  rcases link.pass with direct | ⟨x,hx,zone,pass⟩
  · refine ⟨false,l,link.pre,?_,link.late da⟩
    intro p hp sel u v eq i hi ip
    exact Or.inr (direct p hp sel u v eq i hi ip)
  have receive (A : Pred) (ax : A x) (i : Nat) (reach : path i x es) :
      A i ∨ Ext L es A i := by
    by_cases inside : A i
    · exact .inl inside
    have ix : i ≠ x := fun e => inside (e.symm ▸ ax)
    exact .inr ⟨inside,x,hx,ax,db.hc i x hx ix reach⟩
  rcases cover x hx zone with early | late
  · refine ⟨true,l,link.pre,?_,link.late da⟩
    intro p hp sel u v eq i hi ip
    exact (receive X early i (pass p hp sel u v eq i hi ip)).imp_right (dd.ev i hi)
  · refine ⟨false,l,link.pre,?_,link.late da⟩
    intro p hp sel u v eq i hi ip
    exact (receive Y late i (pass p hp sel u v eq i hi ip)).imp_right (dd.ew i hi)

private theorem split_first {X Y : Pred} {flag : Bool} {ld : History}
    (lab : Loose es L a b) (lac : Loose es L a c)
    (ab : (a,b) ∈ es) (ac : (a,c) ∈ es) (ba : ¬path b a es) (ca : ¬path c a es)
    (dd : BreakAt es L a d (Carry es d b flag X Y) ld) :
    ∃ (f : Side.Order) (P Q R U : Pred), Four es L a b c d f flag P Q R U X Y := by
  obtain ⟨lb,bb⟩ := at_send lab ab ba
  obtain ⟨lc,cc⟩ := at_send lac ac ca
  obtain ⟨f,x,y,z,A,B,C,xy,yz⟩ := sort_times bb cc dd
  let I : Pred := Parents x a
  let J : Pred := fun p => (p,a) ∉ x ∧ (p,a) ∈ y
  let K : Pred := fun p => (p,a) ∉ y ∧ (p,a) ∈ z
  let P := Area es L a I
  let Q := Area es L a J
  let R := Area es L a K
  let U := Late es L a z
  have cp : Control es L a I (fun i => Knows es b i ∧ Knows es c i ∧ Carry es d b flag X Y i) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact reorder (f:=f) (b:=Knows es b) (c:=Knows es c) (d:=Carry es d b flag X Y)
      (A.send p hp h u v eq i hi ip) (B.send p hp (xy h) u v eq i hi ip)
      (C.send p hp (yz (xy h)) u v eq i hi ip)
  have cq : Control es L a J (fun i =>
      second f (Knows es b) (Knows es c) (Carry es d b flag X Y) i ∧
      third f (Knows es b) (Knows es c) (Carry es d b flag X Y) i) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact ⟨B.send p hp h.2 u v eq i hi ip, C.send p hp (yz h.2) u v eq i hi ip⟩
  have cr : Control es L a K (third f (Knows es b) (Knows es c) (Carry es d b flag X Y)) := by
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

/-- The forbidden direction D → C forces C's contact into the early
    D cone. A's contact may use either cone, chosen once for the whole cut. -/
theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Reflex.Shape es a b c d) (ad : Points es L a d) (dc : ¬Points es L d c) :
    ∃ (f : Side.Order) (z : Bool) (P Q R U S T V W X Y : Pred),
      Four es L a b c d f z P Q R U X Y ∧ Side.Duo es L b c S T ∧
      Side.Last es L d b c X V W ∧ Side.Duo es L d b X Y ∧ NoSend L es c Y := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w ha hb nd.1.1
  have lac := Outer.loose w ha hc nd.1.2.1
  have lbc := Outer.loose w hb hc nd.2.1.1
  have ldb := Outer.loose w hd hb (Ne.symm nd.2.1.2)
  have ldc := Outer.loose w hd hc (Ne.symm nd.2.2)
  have bd := Outer.no_back w cl hd hb ch.db
  have cb := Outer.no_back w cl hb hc ch.bc
  have ncd : ¬path c d es := fun p => ch.cd (cl c hc d hd nd.2.2 p)
  have ndc : ¬path d c es := fun p => ch.dc (cl d hd c hc (Ne.symm nd.2.2) p)
  have nda : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  obtain ⟨X,Y,S,T,dd,no,bb,cover⟩ :=
    Side.middle ldb ldc lbc ch.db ch.bc bd cb ncd ndc
  obtain ⟨V,W,cc⟩ := Side.last ldc ch.dc ch.cd ndc dd no cover dc
  obtain ⟨z,l,cut⟩ := virtual_cut ldb dd cover nda ad
  obtain ⟨f,P,Q,R,U,aa⟩ := split_first lab lac ch.ab ch.ac
    (Outer.no_back w cl ha hb ch.ab) (Outer.no_back w cl ha hc ch.ac) cut
  exact ⟨f,z,P,Q,R,U,S,T,V,W,X,Y,aa,bb,cc,dd,no⟩

end RA.Mirror

