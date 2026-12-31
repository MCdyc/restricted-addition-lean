import RestrictedAddition.BasinCuts
import RestrictedAddition.BasinContact

namespace RA.Basin
open Pair Gate Grouped

/-- Ten regions for the sink case. Split B at the direct transfer to C,
D at its forced landing on B, then C at its forced landing on D. -/
theorem build {es : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (bd : ¬Points es L b d) (dc : ¬Points es L d c) :
    ∃ (f g h : Bool) (cd db : Target) (P Q R U S T V W X Y : Pred),
      Inner.EndCone es L a P ∧
      Trio es L b a c f (Knows es c) Q R U ∧
      Trio es L c a d g (ToD es a b c d f h cd db Q R U W X Y) S T V ∧
      Trio es L d a b h (ToB es a b c f db Q R U) W X Y ∧
      (early f db = true → NoSend L es d (fun i => (f = false ∧ R i) ∨ U i)) ∧
      (early f db = false → NoSend L es c (fun i => (h = false ∧ X i) ∨ Y i) ∧ early h cd = true) := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w ha hb nd.1.1
  have lba := Outer.loose w hb ha (Ne.symm nd.1.1)
  have lca := Outer.loose w hc ha (Ne.symm nd.1.2.1)
  have lda := Outer.loose w hd ha (Ne.symm nd.1.2.2)
  have lbc := Outer.loose w hb hc nd.2.1.1
  have lbd := Outer.loose w hb hd nd.2.1.2
  have lcd := Outer.loose w hc hd nd.2.2
  have ldc := Outer.loose w hd hc (Ne.symm nd.2.2)
  have ab := Outer.no_back w cl hb ha ch.ba
  have ac := Outer.no_back w cl hc ha ch.ca
  have ad := Outer.no_back w cl hd ha ch.da
  have cb := Outer.no_back w cl hb hc ch.bc
  have bn : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have dbn : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  have cn : ¬path c d es := fun p => ch.cd (cl c hc d hd nd.2.2 p)
  have dcn : ¬path d c es := fun p => ch.dc (cl d hd c hc (Ne.symm nd.2.2) p)
  have aa : Inner.EndCone es L a (Zone es L a) :=
    ⟨fun _ hi e => ⟨area_parents hi trivial e,pathOfEdge e⟩,
     fun _ hi ext => crosses lab hi ext,area_nosend_loose lab _⟩
  obtain ⟨l,s,cut⟩ := List.append_of_mem ch.bc
  have time : AtTime es L b c l := ⟨c,s,cut,.inl rfl⟩
  have link := time.link lbc (fun e => cb (pathOfEdge e))
  obtain ⟨f,Q,R,U,bb,be,bl⟩ := split lba ab ch.ba link.pre (link.late cb) (cut_cargo w.hf cut)
  obtain ⟨db,k,kp,mb,pass,ban,mc⟩ := contact_b lbd ldc cut bn cn dbn bd bb be bl
  obtain ⟨h,W,X,Y,dd,de,dl⟩ := split lda ad ch.da kp mb pass
  obtain ⟨cd,j,jp,md,move,ok⟩ := contact_d lcd dcn cn dc dd de dl mc
  obtain ⟨g,S,T,V,cc,_,_⟩ := split lca ac ch.ca jp md move
  exact ⟨f,g,h,cd,db,_,Q,R,U,S,T,V,W,X,Y,aa,bb,cc,dd,ban,
    fun neg => ⟨fun i hi mem => mc neg i hi ((dl i hi).mpr mem), ok neg⟩⟩

end RA.Basin
