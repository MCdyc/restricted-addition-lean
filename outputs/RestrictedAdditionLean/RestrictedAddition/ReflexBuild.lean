import RestrictedAddition.ReflexSplit
import RestrictedAddition.FanBack

namespace RA.Reflex
open Pair Grouped Gate

variable {es k s : History} {L : List Nat} {a b c d t : Nat}

/-- If D can contact the part of A rooted after A → C, choose such a
contact. Its cut excludes both A and C from all later input cones of D. -/
private theorem contact (ad : Loose es L a d) (dc : Loose es L d c)
    (ch : Shape es a b c d) (nda : ¬path d a es) (nad : ¬path a d es) (ncd : ¬path c d es)
    (rev : ¬Points es L a d) (e : es = k ++ (a,c)::s) :
    ∃ l x, List.IsPrefix l es ∧ Miss es L d a l ∧ x ∈ L ∧ Zone es L a x ∧
      Cargo es L d (Parents l d) (Knows es x) ∧
      (Gate.Late es L a k x → NoSend L es c (Gate.Late es L d l)) := by
  by_cases no : NoSend L es d (Gate.Late es L a k)
  · have hit : ¬NoSend L es d (Gate.Late es L a []) := by
      intro h
      exact rev (empty_cut ch.da (.inl (fun i hi z =>
        h i hi (area_mono (fun _ _ => List.not_mem_nil) z))))
    obtain ⟨l,x,_,pre,miss,hx,zx,dx,pass⟩ :=
      Fan.choose_back ad ch.ad ch.da nda nad rev (s:=es) rfl hit
    exact ⟨l,x,pre,miss,hx,area_mono (fun _ _ => trivial) zx,pass,
      fun late => (no x hx late dx).elim⟩
  let r := k ++ [(a,c)]
  have cut : es = r ++ s := by rw [e]; simp [r]
  have hit : ¬NoSend L es d (Gate.Late es L a r) := by
    intro h
    apply no
    intro i hi z
    apply h i hi
    refine area_mono (I:=fun p => (p,a) ∉ k) ?_ z
    intro p late
    have ne : a ≠ c := ad.hi _ ch.ac
    simp [r,late,ne]
  obtain ⟨l,x,sub,pre,miss,hx,zx,_,pass⟩ :=
    Fan.choose_back ad ch.ad ch.da nda nad rev cut hit
  have away : a ∉ L := fun h => (List.nodup_cons.mp ad.nd).1 (List.mem_cons_of_mem _ h)
  have ac : (a,c) ∈ l := sub (by simp [r])
  exact ⟨l,x,pre,miss,hx,area_mono (fun _ _ => trivial) zx,pass,
    fun _ => Fan.exclude_c dc ncd away pre ac miss⟩

/-- Sort the two real transfers from A and locate the receiving cone of
the chosen D-contact among the three resulting regions. -/
theorem first (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (rev : ¬Points es L a d) :
    ∃ f j P Q R l, Outer.Trio es L a b c f P Q R ∧ ToA es L a b c d f j P Q R l := by
  classical
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := Outer.loose w ha hb nd.1.1
  have ac := Outer.loose w ha hc nd.1.2.1
  have ad := Outer.loose w ha hd nd.1.2.2
  have dc := Outer.loose w hd hc (Ne.symm nd.2.2)
  have nba := Outer.no_back w cl ha hb ch.ab
  have nca := Outer.no_back w cl ha hc ch.ac
  have nda : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  have nad : ¬path a d es := fun p => ch.ad (cl a ha d hd nd.1.2.2 p)
  have ncd : ¬path c d es := fun p => ch.cd (cl c hc d hd nd.2.2 p)
  obtain ⟨u,v,eb⟩ := List.append_of_mem ch.ab
  obtain ⟨k,s,ec⟩ := List.append_of_mem ch.ac
  obtain ⟨l,x,pre,miss,hx,⟨r,q,p,cut,hp,_,walk⟩,pass,protect⟩ :=
    contact ad dc ch nda nad ncd rev ec
  have tb : AtTime es L a b u := ⟨b,v,eb,.inl rfl⟩
  have tc : AtTime es L a c k := ⟨c,s,ec,.inl rfl⟩
  have lb := tb.link ab (fun e => nba (pathOfEdge e))
  have lc := tc.link ac (fun e => nca (pathOfEdge e))
  let f := decide (List.IsPrefix u k)
  let I : Pred := fun i => (i,a) ∈ u ∧ (i,a) ∈ k
  let H : Pred := fun i => if f then (i,a) ∉ u ∧ (i,a) ∈ k else (i,a) ∈ u ∧ (i,a) ∉ k
  let N : Pred := fun i => (i,a) ∉ u ∧ (i,a) ∉ k
  let P := Area es L a I
  let Q := Area es L a H
  let R := Area es L a N
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix u k
    · have sub : (i,a) ∈ u → (i,a) ∈ k := fun h => ord.subset h
      simp [I,H,N,f,ord]
      grind
    · have sub : (i,a) ∈ k → (i,a) ∈ u :=
        fun h => ((List.prefix_or_prefix_of_prefix lb.pre lc.pre).resolve_left ord).subset h
      simp [I,H,N,f,ord]
      grind
  have cp : Control es L a I (fun i => path i b es ∧ path i c es) := by
    apply Gate.control ab
    intro y hy sel m n e i hi ip
    exact ⟨cut_cargo ab.hf eb y hy sel.1 m n e i hi ip,
      cut_cargo ac.hf ec y hy sel.2 m n e i hi ip⟩
  have cq : Control es L a H (fun i => path i (if f then c else b) es) := by
    apply Gate.control ab
    intro y hy sel m n e i hi ip
    split
    · next yes =>
      simp only [H,ite_eq_left yes] at sel
      exact cut_cargo ac.hf ec y hy sel.2 m n e i hi ip
    · next no =>
      simp only [H,ite_eq_right no] at sel
      exact cut_cargo ab.hf eb y hy sel.1 m n e i hi ip
  have aa : Outer.Trio es L a b c f P Q R := by
    refine ⟨?_,cp.2,cq.2,fun _ hi ext => crosses ab hi ext,?_,?_,?_⟩
    · intro i hi edge
      rcases parts i with y | y | y
      · exact .inl (cp.1 i hi edge y)
      · exact .inr (.inl (cq.1 i hi edge y))
      · exact .inr (.inr ⟨area_parents hi y edge,pathOfEdge edge⟩)
    · rintro i hi (y|y|y) <;> exact area_nosend_loose ab _ i hi y
    · rintro i hi (⟨ft,y⟩|y)
      · apply lb.late nba i hi
        refine area_mono (I:=H) ?_ y
        intro j sel
        simp only [H,ite_eq_left ft] at sel
        exact sel.1
      · exact lb.late nba i hi (area_mono (I:=N) (fun _ e => e.1) y)
    · rintro i hi (⟨ff,y⟩|y)
      · apply lc.late nca i hi
        refine area_mono (I:=H) ?_ y
        intro j sel
        simp [H,ff] at sel
        exact sel.2
      · exact lc.late nca i hi (area_mono (I:=N) (fun _ e => e.2) y)
  rcases parts p with z | z | z
  · have px : P x := ⟨r,q,p,cut,hp,z,walk⟩
    refine ⟨f,.p,P,Q,R,l,aa,pre,miss,?_,by simp⟩
    intro y hy sel m n e i hi ip
    exact (enter w.hc hx px (pass y hy sel m n e i hi ip)).imp_right (aa.ep i hi)
  · have qx : Q x := ⟨r,q,p,cut,hp,z,walk⟩
    refine ⟨f,.q,P,Q,R,l,aa,pre,miss,?_,?_⟩
    · intro y hy sel m n e i hi ip
      exact (enter w.hc hx qx (pass y hy sel m n e i hi ip)).imp_right (aa.eq i hi)
    · rintro (no | ⟨_,ff⟩)
      · contradiction
      · simp [H,ff] at z
        exact protect ⟨r,q,p,cut,hp,z.2,walk⟩
  · have rx : R x := ⟨r,q,p,cut,hp,z,walk⟩
    refine ⟨f,.r,P,Q,R,l,aa,pre,miss,?_,fun _ => protect ⟨r,q,p,cut,hp,z.2,walk⟩⟩
    intro y hy sel m n e i hi ip
    exact (enter w.hc hx rx (pass y hy sel m n e i hi ip)).imp_right (aa.er i hi)

theorem build (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (ad : ¬Points es L a d) (dc : ¬Points es L d c) :
    ∃ f h j P Q R U S T V W X Y,
      Outer.Trio es L a b c f P Q R ∧ Side.Duo es L b c U S ∧
      Third es L a b c d f h j P Q R T V W X ∧ Fourth es L a b c d f h j P Q R W X Y := by
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have bc := Outer.loose w hb hc (w.hi _ ch.bc).2.2
  obtain ⟨f,j,P,Q,R,l,aa,da⟩ := first w cl ch ad
  obtain ⟨U,S,bb⟩ := Outer.one_out bc ch.bc (Outer.no_back w cl hb hc ch.bc)
  obtain ⟨h,T,V,W,X,Y,cc,dd⟩ := split w cl ch da dc
  exact ⟨f,h,j,P,Q,R,U,S,T,V,W,X,Y,aa,⟨bb.pc,bb.ev,bb.ew,bb.mc,bb.md⟩,cc,dd⟩

end RA.Reflex
