import RestrictedAddition.OverhangFour
import RestrictedAddition.OverhangCut

namespace RA.Overhang
open Pair Gate Grouped Tail Spire

variable {es l k : History} {L : List Nat} {a b c d t : Nat} {F G : Pred}

private theorem forkD (ab : Loose es L a b) (r : Slice es L a b l G)
    (e : Extra es L a b (Parents l a) F k) :
    Fork es L a b G F (Top es L a (Parents l a) k) (Rest es L a (Parents l a) k)
      (Late es L a l) := by
  let I : Pred := fun i => Parents l a i ∧ (i,a) ∈ k
  let J : Pred := fun i => Parents l a i ∧ (i,a) ∉ k
  have cp : Control es L a I (fun i => G i ∧ F i) := by
    apply control ab
    intro p hp sel u v eq i hi ip
    exact ⟨r.pass p hp sel.1 u v eq i hi ip,e.pass p hp sel u v eq i hi ip⟩
  have cq : Control es L a J G := by
    apply control ab
    intro p hp sel
    exact r.pass p hp sel.1
  refine ⟨?_,cp.2,cq.2,fun _ hi ext => crosses ab hi ext,?_,r.ban,e.ban⟩
  · intro i hi edge
    by_cases prior : Parents l a i
    · by_cases x : (i,a) ∈ k
      · exact .inl (cp.1 i hi edge ⟨prior,x⟩)
      · exact .inr (.inl (cq.1 i hi edge ⟨prior,x⟩))
    · exact .inr (.inr ⟨area_parents hi prior edge,pathOfEdge edge⟩)
  · rintro i hi (p|p|p) <;> exact area_nosend_loose ab _ i hi p

/-- Compare contacts with the first cones of C and D separately.
    A forward contact splits the first cone of A. When both contacts
    point back to A, each splits its own sending cone instead. -/
theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Spire.Shape es a b c d) (ad : ¬Points es L a d)
    (bd : ∃ u, Contact es L b d u) (hit : Drop.Hit es L a b c d) :
    (∃ e g P Q R U S T V W X Y J, Front es L a b c d e g P Q R U S T V W X Y J) ∨
    (∃ g P Q R U S T V W X Y J K, Overhang.Back es L a b c d g P Q R U S T V W X Y J K) := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w ha hb nd.1.1
  have lac := Outer.loose w ha hc nd.1.2.1
  have lad := Outer.loose w ha hd nd.1.2.2
  have lda := Outer.loose w hd ha (Ne.symm nd.1.2.2)
  have lbc := Outer.loose w hb hc nd.2.1.1
  have lbd := Outer.loose w hb hd nd.2.1.2
  have lcd := Outer.loose w hc hd nd.2.2
  have ba := Outer.no_back w cl ha hb ch.ab
  have ca := Outer.no_back w cl ha hc ch.ac
  have cb := Outer.no_back w cl hb hc ch.bc
  have dc := Outer.no_back w cl hc hd ch.cd
  have an : ¬path a d es := fun p => ch.ad (cl a ha d hd nd.1.2.2 p)
  have da : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  obtain ⟨l,s,k,r,ab,ac,lk,no⟩ := hit
  obtain ⟨v,av,mb⟩ := cut w cl ch ad ab ac lk no
  have dr := Drop.after_ac lac lad ac ch.cd ca da an
  have eb := actual_cut lab ab ba
  have ec := actual_cut lac ac ca
  have ban : Miss es L a b k := fun i hi area =>
    eb.ban i hi (area_mono (I:=fun p => (p,a) ∉ k) (fun _ h m => h (lk m)) area)
  have aa := truncate lab eb ec ban
  obtain ⟨z,j,bc⟩ := List.append_of_mem ch.bc
  obtain ⟨u,o,cd⟩ := List.append_of_mem ch.cd
  have bc' := actual_cut lbc bc cb
  have cd' := actual_cut lcd cd dc
  have cc := cd'.two lcd
  have dd := av.two lda
  obtain ⟨q,bcnt⟩ := bd
  have bd' := to_early lbd bcnt mb dd
  have bb := three lbc lbd bc' bd'
  rcases duel lac (guard_of_forbid ca) (guard_before w.hf cd an) aa.ep cc.ep with
    ⟨h,left⟩|⟨h,right⟩
  · obtain ⟨P,J,fg⟩ := four (e:=true) (d:=d) (V:=Gate.Early es L c u)
      (X:=Gate.Early es L d v) lab eb ec ban left
    obtain ⟨g,U,S,T,mid⟩ := bb
    exact .inl ⟨true,g,P,_,_,U,S,T,_,_,_,_,J,fg,mid,cc,dd,dr,mb⟩
  have bare (i) (hi : i ∈ L) (ext : Ext L es (Gate.Early es L d v) i) :
      path i d es := (dd.ep i hi ext).1
  rcases duel lad (guard_of_forbid da) (guard_of_forbid an) aa.ep bare with
    ⟨n,left⟩|⟨n,back⟩
  · obtain ⟨P,J,fg⟩ := four (e:=false) (d:=d) (V:=Gate.Early es L c u)
      (X:=Gate.Early es L d v) lab eb ec ban left
    obtain ⟨g,U,S,T,mid⟩ := bb
    exact .inl ⟨false,g,P,_,_,U,S,T,_,_,_,_,J,fg,mid,cc,dd,dr,mb⟩
  let X := Top es L d (Parents v d) n
  let J := Rest es L d (Parents v d) n
  let Q := Between es L a l k
  have extended : Slice es L b d q (fun i =>
      X i ∨ J i ∨ (path i d es ∧ ToA es a c Q i)) := by
    refine ⟨bd'.pre,bd'.ban,?_⟩
    intro p hp sel u' v' eq i hi ip
    rcases bd'.pass p hp sel u' v' eq i hi ip with area|path'
    · exact (part area n).imp_right Or.inl
    · exact .inr (.inr path')
  obtain ⟨g,U,S,T,mid⟩ := three lbc lbd bc' extended
  exact .inr ⟨g,_,_,_,U,S,T,_,_,X,_,J,_,aa,mid,Spire.fork lcd cd' right,
    forkD lda av back,dr,mb⟩

end RA.Overhang
