import RestrictedAddition.ApexFirst
import RestrictedAddition.ApexChain
import RestrictedAddition.OuterMiddle

namespace RA.Apex
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat} {S T X Y : Pred} {db : Bool}

private theorem third (base : Loose es L c d) (cn : ¬path c d es) (dn : ¬path d c es)
    (rev : ¬Points es L d c) (dd : Last es L b c d db S T X Y)
    (no : db = true → NoSend L es c Y)
    (all : ∀ i ∈ L, Zone es L d i → X i ∨ Y i) :
    ∃ cd V W, (cd = true → db = false) ∧ Third es L b c d cd db S T V W X Y := by
  obtain ⟨k,r,x,eq,hx,zone,md⟩ :=
    forced_contact base (fun e => cn (pathOfEdge e)) (fun e => dn (pathOfEdge e)) dn rev
  have carry : ∃ cd, (cd = true → db = false) ∧
      Cargo es L c (Parents k c) (ToD es b c d cd db S T X Y) := by
    have enter_region (A : Pred) (ax : A x) (i : Nat) (reach : path i x es) :
        A i ∨ Ext L es A i := by
      by_cases ai : A i
      · exact .inl ai
      have ix : i ≠ x := fun e => ai (e.symm ▸ ax)
      exact .inr ⟨ai,x,hx,ax,base.hc i x hx ix reach⟩
    rcases all x hx zone with xx | yx
    · refine ⟨false,fun h => Bool.noConfusion h,?_⟩
      intro p hp sel u v e i hi ip
      have reach := cut_cargo base.hf eq p hp sel u v e i hi ip
      exact (enter_region X xx i reach).imp_right (dd.ex i hi)
    · have cx : (c,x) ∈ es := by rw [eq]; simp
      refine ⟨true,fun _ => Bool.eq_false_iff.mpr (fun h => no h x hx yx cx),?_⟩
      intro p hp sel u v e i hi ip
      have reach := cut_cargo base.hf eq p hp sel u v e i hi ip
      exact (enter_region Y yx i reach).imp_right (dd.ey i hi)
  obtain ⟨cd,ok,pass⟩ := carry
  have info := control base pass
  refine ⟨cd,Gate.Early es L c k,Late es L c k,ok,?_,info.2,
    fun _ hi ext => crosses base hi ext,?_,md⟩
  · intro i hi edge
    by_cases early : (i,c) ∈ k
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · rintro i hi (h|h) <;> exact area_nosend_loose base _ i hi h

theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (bd : ¬Points es L b d) (dc : ¬Points es L d c) :
    ∃ (f : Side.Order) (cd db : Bool) (P Q R U S T V W X Y : Pred),
      (cd = true → db = false) ∧ Side.Four es L a b c d f P Q R U ∧
      Side.Duo es L b c S T ∧ (db = false → NoSend L es d T) ∧
      Third es L b c d cd db S T V W X Y ∧ Last es L b c d db S T X Y ∧
      (db = true → NoSend L es c Y) := by
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have bc := Outer.loose w hb hc nd.2.1.1
  have lbd := Outer.loose w hb hd nd.2.1.2
  have lcd := Outer.loose w hc hd nd.2.2
  have ldc := Outer.loose w hd hc (Ne.symm nd.2.2)
  have cb := Outer.no_back w cl hb hc ch.bc
  have bn : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have dn : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  have cn : ¬path c d es := fun p => ch.cd (cl c hc d hd nd.2.2 p)
  have nc : ¬path d c es := fun p => ch.dc (cl d hd c hc (Ne.symm nd.2.2) p)
  obtain ⟨f,P,Q,R,U,aa⟩ := first w cl ch
  obtain ⟨db,S,T,X,Y,bb,no,dd,ny,all⟩ := chain bc lbd ldc ch.bc cb bn cn dn bd
  obtain ⟨cd,V,W,ok,cc⟩ := third lcd cn nc dc dd ny all
  exact ⟨f,cd,db,P,Q,R,U,S,T,V,W,X,Y,ok,aa,bb,no,cc,dd,ny⟩

end RA.Apex
