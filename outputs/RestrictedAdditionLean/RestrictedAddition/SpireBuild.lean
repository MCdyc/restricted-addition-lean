import RestrictedAddition.SpireRefine

namespace RA.Spire
open Pair Gate Grouped Tail

variable {es : History} {L : List Nat} {a b c d t : Nat}

theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d)
    (ad : ¬Points es L a d) (bd : ∃ u, Tail.Contact es L d b u) :
    (∃ f z h P Q R U S T V W X Y J, AB es L a b c d f z h P Q R U S T V W X Y J) ∨
    (∃ f h P Q R U S T V W X Y J, BA es L a b c d f h P Q R U S T V W X Y J) ∨
    (∃ h P Q R U S T V W X Y J K, AC es L a b c d h P Q R U S T V W X Y J K) ∨
    (∃ h P Q R U S T V W X Y J K, CA es L a b c d h P Q R U S T V W X Y J K) := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := Outer.loose w ha hb nd.1.1
  have ac := Outer.loose w ha hc nd.1.2.1
  have la := Outer.loose w ha hd nd.1.2.2
  have bc := Outer.loose w hb hc nd.2.1.1
  have lb := Outer.loose w hb hd nd.2.1.2
  have cd := Outer.loose w hc hd nd.2.2
  have da := reverse_loose la
  have db := reverse_loose lb
  have nba := Outer.no_back w cl ha hb ch.ab
  have nca := Outer.no_back w cl ha hc ch.ac
  have ncb := Outer.no_back w cl hb hc ch.bc
  have ndc := Outer.no_back w cl hc hd ch.cd
  have nad : ¬path a d es := fun p => ch.ad (cl a ha d hd nd.1.2.2 p)
  have nda : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  have nbd : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have ndb : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  obtain ⟨l,u,eab⟩ := List.append_of_mem ch.ab
  obtain ⟨k,r,eac⟩ := List.append_of_mem ch.ac
  obtain ⟨j,s,ebc⟩ := List.append_of_mem ch.bc
  obtain ⟨m,q,ecd⟩ := List.append_of_mem ch.cd
  obtain ⟨f,z,I,Q,R,aa⟩ := initial ab ac la db eab eac ch.cd nba nca nad nda nbd ad
  obtain ⟨v,dsA⟩ := aa.send
  have bcut := actual_cut bc ebc ncb
  have ccut := actual_cut cd ecd ndc
  have bb := bcut.two bc
  have cc := ccut.two cd
  have ms := protect bc lb ebc ch.cd nbd ndb bcut.ban
  obtain ⟨w',z'⟩ := bd
  have dsB := to_early db z' ms bb
  have binfo : ∀ i ∈ L, Ext L es (Gate.Early es L b j) i → path i b es :=
    fun _ hi ext => crosses bc hi ext
  rcases duel bc (guard_of_forbid ncb) (guard_before w.hf ecd nbd) binfo cc.ep with
    ⟨t',eb⟩ | ⟨t',ec⟩
  · obtain ⟨h,W,X,Y,dd⟩ := three da db dsA (to_b_split dsB t')
    cases z with
    | true =>
      have dr : NoSend L es d (fun i => Q i ∨ R i) := by simpa using aa.dr
      exact .inr (.inl ⟨f,h,_,Q,R,_,_,_,_,W,X,Y,_,aa.aa,fork bc bcut eb,cc,dd,dr,ms⟩)
    | false =>
      have ord := aa.ok.resolve_left (by decide)
      subst f
      have dr : NoSend L es d R := fun i hi h => aa.dr i hi (.inr h)
      rcases duel ac (guard_of_forbid nca) (guard_before w.hf ecd nad) aa.aa.ep cc.ep with
        ⟨n,xa⟩ | ⟨n,xc⟩
      · exact .inr (.inr (.inl ⟨h,_,Q,R,_,_,_,_,W,X,Y,_,_,four ab aa xa,
          fork bc bcut eb,cc,dd,dr,ms⟩))
      · exact .inr (.inr (.inr ⟨h,_,Q,R,_,_,_,_,W,X,Y,_,_,aa.aa,
          fork bc bcut (to_c_split eb n),fork cd ccut xc,dd,dr,ms⟩))
  · obtain ⟨h,W,X,Y,dd⟩ := three da db dsA dsB
    exact .inl ⟨f,z,h,_,Q,R,_,_,_,_,W,X,Y,_,aa.aa,bb,fork cd ccut ec,dd,aa.dr,ms,aa.ok⟩

end RA.Spire
