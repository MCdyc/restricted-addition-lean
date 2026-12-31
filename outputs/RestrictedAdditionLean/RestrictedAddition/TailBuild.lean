import RestrictedAddition.TailTargets
import RestrictedAddition.TailBan
import RestrictedAddition.TailSelect
import RestrictedAddition.QuadOrder

namespace RA.Tail
open Pair Gate Grouped
variable {es : History} {L : List Nat} {a b c d t : Nat}

theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) :
    Quad.Ordered es L d a b c ∨
    (∃ f g P Q R U S T V W X Y, Dagger es L a b c d f g P Q R U S T V W X Y) ∨
    (∃ f g z P Q R U S T V W X Y, Bow es L a b c d f g z P Q R U S T V W X Y) ∨
    (∃ f P Q R U S T V W X Y, Low es L a b c d f P Q R U S T V W X Y) ∨
    (∃ f P Q R U S T V W X Y, High es L a b c d f P Q R U S T V W X Y) := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := Outer.loose w ha hb nd.1.1
  have ac := Outer.loose w ha hc nd.1.2.1
  have da := Outer.loose w hd ha (Ne.symm nd.1.2.2)
  have bc := Outer.loose w hb hc nd.2.1.1
  have bd := Outer.loose w hb hd nd.2.1.2
  have cd := Outer.loose w hc hd nd.2.2
  have db := Outer.loose w hd hb (Ne.symm nd.2.1.2)
  have dc := Outer.loose w hd hc (Ne.symm nd.2.2)
  obtain ⟨f,P,Q,R,aa⟩ := Outer.two_out ab ac ch.ab ch.ac nd.2.1.1
    (Outer.no_back w cl ha hb ch.ab) (Outer.no_back w cl ha hc ch.ac)
  obtain ⟨k,s,eq⟩ := List.append_of_mem ch.bc
  obtain ⟨j,u,eda⟩ := List.append_of_mem ch.da
  have bcut := actual_cut bc eq (Outer.no_back w cl hb hc ch.bc)
  have dcut := actual_cut da eda (Outer.no_back w cl hd ha ch.da)
  have bb := bcut.two bc
  have dd := dcut.two da
  obtain ⟨mb,mc⟩ := late_bans w cl ch eda
  rcases select w cl ch eq with ⟨pdb,pdc⟩ | ⟨⟨l,x⟩,⟨v,y⟩⟩ | ⟨⟨l,x⟩,⟨v,y⟩⟩ | ⟨⟨l,x⟩,last⟩
  · exact .inl ⟨direct da ch.da,pdb,pdc,direct ab ch.ab,direct ac ch.ac,direct bc ch.bc⟩
  · obtain ⟨g,U,S,T,bq⟩ := three bc bd bcut (to_early bd x mb dd)
    have cq := (to_early cd y mc dd).two cd
    exact .inr (.inl ⟨f,g,P,Q,R,U,S,T,_,_,_,_,aa,bq,cq,dd,mb,mc⟩)
  · have cc := one cd
    have dq := truncate dc (to_zone dc y cc) dcut mc
    obtain ⟨z,q⟩ := bowTarget bd x mb dq
    obtain ⟨g,U,S,T,bq⟩ := three bc bd bcut q
    exact .inr (.inr (.inl ⟨f,g,z,P,Q,R,U,S,T,_,_,_,_,aa,bq,cc,dq,mb⟩))
  · rcases last with ⟨low,v,y⟩ | ⟨v,y⟩
    · have dq := truncate db (to_early db y low bb) dcut mb
      have cq := (lowTarget cd x mc dd v).two cd
      exact .inr (.inr (.inr (.inl ⟨f,P,Q,R,_,_,_,_,_,_,_,aa,bb,cq,dq,low,mc⟩)))
    · have dq := truncate db (highDB db y bb) dcut mb
      have cq := (highTarget cd x mc y.banC dq).two cd
      exact .inr (.inr (.inr (.inr ⟨f,P,Q,R,_,_,_,_,_,_,_,aa,bb,cq,dq,highBans mc y.banC⟩)))

end RA.Tail
