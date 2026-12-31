import RestrictedAddition.CrossRegions

namespace RA.Cross
open Pair Grouped Gate

/-- Each diagonal contributes a reverse contact. The split at A feeds
the cut at C, and the split at B feeds the cut at D. -/
theorem build {es : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (rev : ¬Points es L a c) (rev2 : ¬Points es L b d) :
    ∃ f h z P Q R S T V W U X Y,
      Outer.Trio es L a b d f P Q R ∧
      NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i) ∧
      Side.Duo es L b c S T ∧ NoSend L es d T ∧
      Inner.Third es L a b c d f h z P Q V W U ∧ Side.Last es L b c d S X Y := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := Outer.loose w ha hb nd.1.1
  have ac := Outer.loose w ha hc nd.1.2.1
  have ad := Outer.loose w ha hd nd.1.2.2
  have bc := Outer.loose w hb hc nd.2.1.1
  have bd := Outer.loose w hb hd nd.2.1.2
  have cd := Outer.loose w hc hd nd.2.2
  have cb := Outer.no_back w cl hb hc ch.bc
  have dc := Outer.no_back w cl hc hd ch.cd
  have nbd : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have ndb : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  obtain ⟨f,P,Q,R,aa,noA,allA⟩ :=
    Inner.first_of_edges ab ac ad ch.ab ch.ad ch.bc ch.ac ch.ca nd.2.1.2 cl
  obtain ⟨h,z,V,W,U,cc⟩ :=
    Inner.third_of_edges ac cd ch.ac ch.ca ch.cd cl dc aa noA allA rev
  obtain ⟨S,T,_,_,bb,noB,_,allB⟩ := Side.middle bc bd cd ch.bc ch.cd cb dc ndb nbd
  obtain ⟨X,Y,dd⟩ := Side.last bd ch.bd ch.db nbd bb noB allB rev2
  exact ⟨f,h,z,P,Q,R,S,T,V,W,U,X,Y,aa,noA,bb,noB,cc,dd⟩

end RA.Cross
