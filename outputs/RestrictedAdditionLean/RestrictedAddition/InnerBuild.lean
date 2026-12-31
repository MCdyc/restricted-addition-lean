import RestrictedAddition.InnerFirst
import RestrictedAddition.InnerThird

namespace RA.Inner
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat}

private theorem end_cone (da : Loose es L d a) : EndCone es L d (Zone es L d) :=
  ⟨fun _ hi e => ⟨area_parents hi trivial e,pathOfEdge e⟩,
   fun _ hi ext => crosses da hi ext,area_nosend_loose da _⟩

theorem chain_caps (w : Setup es L [a,b,c,d] t) (ch : Chain es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 2 ∧
    sends es [a,b,c,d] c ≤ 1 ∧ sends es [a,b,c,d] d ≤ 3 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev ch.ab,rev ch.ad,rev ch.bc,rev ch.bd,rev ch.cd,ch.ac,ch.ca,
    ch.ab,ch.ad,ch.bc,ch.bd,ch.cd]

theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Chain es a b c d) (rev : ¬Points es L a c) :
    ∃ f g h z P Q R U S T V W X Y,
      Outer.Trio es L a b d f P Q R ∧
      NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i) ∧
      Outer.Trio es L b c d g U S T ∧
      Third es L a b c d f h z P Q V W X ∧ EndCone es L d Y := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lac := Outer.loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1
  have lad := Outer.loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lbd := Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have lda := Outer.loose w (a:=d) (b:=a) (by simp) (by simp) (Ne.symm nd.1.2.2)
  obtain ⟨f,P,Q,R,aa,no,all⟩ := first lab lac lad ch cl
  obtain ⟨g,U,S,T,bb⟩ := Outer.two_out lbc lbd ch.bc ch.bd nd.2.2
    (Outer.no_back w cl (a:=b) (b:=c) (by simp) (by simp) ch.bc)
    (Outer.no_back w cl (a:=b) (b:=d) (by simp) (by simp) ch.bd)
  obtain ⟨h,z,V,W,X,cc⟩ := third lac lcd ch cl
    (Outer.no_back w cl (a:=c) (b:=d) (by simp) (by simp) ch.cd) aa no all rev
  exact ⟨f,g,h,z,P,Q,R,U,S,T,V,W,X,_,aa,no,bb,cc,end_cone lda⟩

end RA.Inner
