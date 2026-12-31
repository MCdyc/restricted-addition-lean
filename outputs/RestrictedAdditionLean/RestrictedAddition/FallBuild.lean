import RestrictedAddition.FallRegions
import RestrictedAddition.SpireReach

namespace RA.Fall
open Grouped Gate Pair Diagonal

variable {es : History} {L : List Nat} {a b c d t : Nat}

private theorem split_first {S X Y : Pred} {flag : Bool} {ld : History}
    (lab : Loose es L a b) (lac : Loose es L a c)
    (ab : (a,b) ∈ es) (ac : (a,c) ∈ es) (ba : ¬path b a es) (ca : ¬path c a es)
    (dd : BreakAt es L a d (Carry es b c d flag S X Y) ld) :
    ∃ (f : Side.Order) (P Q R U : Pred), Four es L a b c d f flag P Q R U S X Y := by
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
  have cp : Control es L a I (fun i => Knows es b i ∧ Knows es c i ∧ Carry es b c d flag S X Y i) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact reorder (f:=f) (b:=Knows es b) (c:=Knows es c) (d:=Carry es b c d flag S X Y)
      (A.send p hp h u v eq i hi ip) (B.send p hp (xy h) u v eq i hi ip)
      (C.send p hp (yz (xy h)) u v eq i hi ip)
  have cq : Control es L a J (fun i =>
      second f (Knows es b) (Knows es c) (Carry es b c d flag S X Y) i ∧
      third f (Knows es b) (Knows es c) (Carry es b c d flag S X Y) i) := by
    apply control lab
    intro p hp h u v eq i hi ip
    exact ⟨B.send p hp h.2 u v eq i hi ip, C.send p hp (yz h.2) u v eq i hi ip⟩
  have cr : Control es L a K (third f (Knows es b) (Knows es c) (Carry es b c d flag S X Y)) := by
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

/-- B cannot point to D, so the D contact is forced into the early
B cone. The virtual transfer from A can use either resulting D cone. -/
theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Spire.Shape es a b c d) (ad : Points es L a d) (bd : ¬Points es L b d) :
    ∃ (f : Side.Order) (z : Bool) (P Q R U S T V W X Y : Pred),
      Four es L a b c d f z P Q R U S X Y ∧ Side.Duo es L b c S T ∧ NoSend L es d T ∧
      Side.Duo es L c d V W ∧ Side.Last es L b c d S X Y := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w ha hb nd.1.1
  have lac := Outer.loose w ha hc nd.1.2.1
  have lad := Outer.loose w ha hd nd.1.2.2
  have lbc := Outer.loose w hb hc nd.2.1.1
  have lbd := Outer.loose w hb hd nd.2.1.2
  have ldb := Outer.loose w hd hb (Ne.symm nd.2.1.2)
  have lcd := Outer.loose w hc hd nd.2.2
  have cb := Outer.no_back w cl hb hc ch.bc
  have dc := Outer.no_back w cl hc hd ch.cd
  have bn : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have db : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  have da : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  obtain ⟨S,T,V,W,bb,no,cc,all⟩ := Side.middle lbc lbd lcd ch.bc ch.cd cb dc db bn
  have early : ∀ x ∈ L, Zone es L b x → (d,x) ∈ es → S x :=
    fun x hx z dx => (all x hx z).resolve_right (fun t => no x hx t dx)
  obtain ⟨k,dd⟩ := Spire.backward ldb db bn bd early bb.ev
  obtain ⟨z,l,cut⟩ := Spire.forward lad da ad dd
  obtain ⟨f,P,Q,R,U,aa⟩ := split_first (S:=S) (flag:=z)
    (X:=Gate.Early es L d k) (Y:=Late es L d k) (ld:=l) lab lac ch.ab ch.ac
    (Outer.no_back w cl ha hb ch.ab) (Outer.no_back w cl ha hc ch.ac)
    ⟨cut.pre,cut.pass,cut.ban⟩
  exact ⟨f,z,P,Q,R,U,S,T,V,W,_,_,aa,bb,no,cc,dd.pa,dd.ep,dd.eq,dd.ma,dd.mb⟩

end RA.Fall
