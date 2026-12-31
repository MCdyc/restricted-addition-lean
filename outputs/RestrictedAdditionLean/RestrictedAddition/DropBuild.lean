import RestrictedAddition.DropFirst
import RestrictedAddition.SpireReach

namespace RA.Drop
open Grouped Gate Pair

/-- A cannot point to D. Outside the middle-contact case, D's transfer
must land on P. The cut from B to D may use either resulting D cone. -/
theorem build {es : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Spire.Shape es a b c d) (ad : ¬Points es L a d) (bd : Points es L b d)
    (ban : ¬Hit es L a b c d) :
    ∃ (f g z : Bool) (P Q R U S T V W X Y : Pred),
      Outer.Trio es L a b c f P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      Tail.Three es L b c d g (Knows es c) (Carry es a b c d z P X Y) U S T ∧
      Side.Duo es L c d V W ∧ Outer.Last es L a b c d P X Y := by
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
  have lda := Outer.loose w hd ha (Ne.symm nd.1.2.2)
  have lcd := Outer.loose w hc hd nd.2.2
  have cb := Outer.no_back w cl hb hc ch.bc
  have dc := Outer.no_back w cl hc hd ch.cd
  have an : ¬path a d es := fun p => ch.ad (cl a ha d hd nd.1.2.2 p)
  have db : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  have da : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  have ba := Outer.no_back w cl ha hb ch.ab
  have ca := Outer.no_back w cl ha hc ch.ac
  obtain ⟨f,P,Q,R,aa,no,all⟩ := first lab lac lad ch ba ca da an ban
  have early : ∀ x ∈ L, Zone es L a x → (d,x) ∈ es → P x :=
    fun x hx z dx => (all x hx z).resolve_right (fun t => no x hx t dx)
  obtain ⟨k,dd⟩ := Spire.backward lda da an ad early aa.ep
  obtain ⟨z,l,cut⟩ := Spire.forward lbd db bd dd
  obtain ⟨j,s,e⟩ := List.append_of_mem ch.bc
  obtain ⟨g,U,S,T,bb⟩ := Tail.three lbc lbd (Tail.actual_cut lbc e cb) cut
  obtain ⟨m,r,eq⟩ := List.append_of_mem ch.cd
  have cc := (Tail.actual_cut lcd eq dc).two lcd
  exact ⟨f,g,z,P,Q,R,U,S,T,_,_,_,_,aa,no,bb,
    ⟨cc.pa,cc.ep,cc.eq,cc.ma,cc.mb⟩,dd.pa,dd.ep,dd.eq,dd.ma,dd.mb⟩

end RA.Drop
