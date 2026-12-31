import RestrictedAddition.InnerRegions

namespace RA.Inner
open Pair Gate Grouped

variable {es l k : History} {L : List Nat} {a b c d : Nat} {f z : Bool} {P Q R : Pred}

/-- The last contact goes from c to the a cone. Its destination fixes
    one choice of P or Q for all labels sent through this contact. -/
private theorem virtual_cut (ac : Loose es L a c) (mac : (a,c) ∉ es) (mca : (c,a) ∉ es)
    (cl : Clear es [a,b,c,d]) (aa : Outer.Trio es L a b d f P Q R)
    (no : NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i))
    (all : ∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) (rev : ¬Points es L a c) :
    ∃ l z, List.IsPrefix l es ∧ Miss es L c a l ∧
      Cargo es L c (Parents l c) (Arrive es a b d f z P Q) := by
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Zone es L c e.2) ∨ (e.1 = c ∧ Zone es L a e.2))
  rcases last_match contact es with none | ⟨l,s,⟨v,x⟩,eq,⟨hx,h⟩,final⟩
  · exact (rev (empty_cut mca (.inl fun i hi z ci => none _ ci ⟨hi,.inr ⟨rfl,z⟩⟩))).elim
  change v = a ∧ Zone es L c x ∨ v = c ∧ Zone es L a x at h
  rcases h with ⟨rfl,zc⟩ | ⟨vc,za⟩
  · exact (rev (at_contact ac mca eq (.inr ⟨hx,zc⟩)
      fun i hi z ci => final _ ci ⟨hi,.inr ⟨rfl,z⟩⟩)).elim
  subst v
  have ca : Loose es L c a :=
    ⟨ac.hi,ac.hf,(List.Perm.swap c a L).nodup ac.nd,ac.ho,ac.hc⟩
  have cx : (c,x) ∈ es := by rw [eq]; simp
  have link := contact_link ca mac eq (.inr ⟨hx,za⟩)
    (fun i hi z ai => final _ ai ⟨hi,.inl ⟨rfl,z⟩⟩)
  have ne : a ≠ c := fun e =>
    (List.nodup_cons.mp ac.nd).1 (List.mem_cons.mpr (.inl e))
  have blocked : ¬path a c es := fun p => mac (cl a (by simp) c (by simp) ne p)
  have receive (A : Pred) (ax : A x) (i : Nat) (reach : path i x es) :
      A i ∨ Ext L es A i := by
    by_cases inside : A i
    · exact .inl inside
    have ix : i ≠ x := fun e => inside (e.symm ▸ ax)
    exact .inr ⟨inside,x,hx,ax,ac.hc i x hx ix reach⟩
  rcases all x hx za with px | qx | rx
  · refine ⟨l,true,link.pre,link.late blocked,?_⟩
    intro p hp sel u r cut i hi ip
    have reach := cut_cargo ac.hf eq p hp sel u r cut i hi ip
    simpa [Arrive] using (receive P px i reach).imp_right (aa.ep i hi)
  · have nf : f = false := Bool.eq_false_iff.mpr (fun h => no x hx (.inl ⟨h,qx⟩) cx)
    refine ⟨l,false,link.pre,link.late blocked,?_⟩
    intro p hp sel u r cut i hi ip
    have reach := cut_cargo ac.hf eq p hp sel u r cut i hi ip
    simpa [Arrive,nf] using (receive Q qx i reach).imp_right (aa.eq i hi)
  · exact (no x hx (.inr rx) cx).elim

private theorem direct_cut (cd : Loose es L c d) (edge : (c,d) ∈ es)
    (nd : ¬path d c es) :
    ∃ k, List.IsPrefix k es ∧ Miss es L c d k ∧ Cargo es L c (Parents k c) (Knows es d) := by
  obtain ⟨k,s,eq⟩ := List.append_of_mem edge
  have link : Link es L c d k := by
    apply contact_link cd (fresh_asymm cd.hf (cd.hi _ edge) edge) eq (.inl rfl)
    intro i hi zone di
    have ne : c ≠ i := fun h => (List.nodup_cons.mp cd.nd).1
      (List.mem_cons_of_mem _ (h.symm ▸ hi))
    apply area_nosend_loose cd _ i hi zone
    apply cd.hc c i hi ne
    rw [eq]
    exact join_path (pathRefl _ k)
      (show path c i ((c,d)::s) from .inr ⟨rfl,pathOfEdge di⟩)
  exact ⟨k,link.pre,link.late nd,cut_cargo cd.hf eq⟩

/-- Split the inputs of c according to the relative order of the last
    contact with the a cone and the direct transfer to d. -/
private theorem combine (cd : Loose es L c d)
    (lp : List.IsPrefix l es) (ma : Miss es L c a l)
    (ca : Cargo es L c (Parents l c) (Arrive es a b d f z P Q))
    (kp : List.IsPrefix k es) (md : Miss es L c d k)
    (pass : Cargo es L c (Parents k c) (Knows es d)) :
    ∃ h V W X, Third es L a b c d f h z P Q V W X := by
  classical
  let h := decide (List.IsPrefix l k)
  let I : Pred := fun i => (i,c) ∈ l ∧ (i,c) ∈ k
  let H : Pred := fun i => if h then (i,c) ∉ l ∧ (i,c) ∈ k else (i,c) ∈ l ∧ (i,c) ∉ k
  let N : Pred := fun i => (i,c) ∉ l ∧ (i,c) ∉ k
  let V := Area es L c I
  let W := Area es L c H
  let X := Area es L c N
  let A := Arrive es a b d f z P Q
  let T : Pred := fun i => if h then path i d es else A i
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix l k
    · have sub : (i,c) ∈ l → (i,c) ∈ k := fun hi => ord.subset hi
      simp [I,H,N,h,ord]
      grind
    · have sub : (i,c) ∈ k → (i,c) ∈ l :=
        fun hi => ((List.prefix_or_prefix_of_prefix lp kp).resolve_left ord).subset hi
      simp [I,H,N,h,ord]
      grind
  have cv : Control es L c I (fun i => path i d es ∧ A i) := by
    apply control cd
    intro p hp sel u v eq i hi ip
    exact ⟨pass p hp sel.2 u v eq i hi ip,ca p hp sel.1 u v eq i hi ip⟩
  have cw : Control es L c H T := by
    apply control cd
    intro p hp sel u v eq i hi ip
    by_cases first : h = true
    · simp only [H,ite_eq_left first] at sel
      rw [show T i = path i d es by simp [T,first]]
      exact pass p hp sel.2 u v eq i hi ip
    · simp only [H,ite_eq_right first] at sel
      rw [show T i = A i by simp [T,first]]
      exact ca p hp sel.1 u v eq i hi ip
  refine ⟨h,V,W,X,?_,cv.2,cw.2,fun _ hi ext => crosses cd hi ext,?_,?_,?_⟩
  · intro i hi edge
    rcases parts i with y | y | y
    · exact .inl (cv.1 i hi edge y)
    · exact .inr (.inl (cw.1 i hi edge y))
    · exact .inr (.inr ⟨area_parents hi y edge,pathOfEdge edge⟩)
  · rintro i hi (y|y|y) <;> exact area_nosend_loose cd _ i hi y
  · rintro i hi (⟨ht,y⟩|y)
    · apply ma i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp only [H,ite_eq_left ht] at sel
      exact sel.1
    · exact ma i hi (area_mono (I:=N) (fun _ s => s.1) y)
  · rintro i hi (⟨hf,y⟩|y)
    · apply md i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp [H,hf] at sel
      exact sel.2
    · exact md i hi (area_mono (I:=N) (fun _ s => s.2) y)

theorem third_of_edges (ac : Loose es L a c) (cd : Loose es L c d)
    (mac : (a,c) ∉ es) (mca : (c,a) ∉ es) (ecd : (c,d) ∈ es)
    (cl : Clear es [a,b,c,d]) (nd : ¬path d c es) (aa : Outer.Trio es L a b d f P Q R)
    (no : NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i))
    (all : ∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) (rev : ¬Points es L a c) :
    ∃ h z V W X, Third es L a b c d f h z P Q V W X := by
  obtain ⟨l,z,lp,ma,ca⟩ := virtual_cut ac mac mca cl aa no all rev
  obtain ⟨k,kp,md,pass⟩ := direct_cut cd ecd nd
  obtain ⟨h,V,W,X,r⟩ := combine cd lp ma ca kp md pass
  exact ⟨h,z,V,W,X,r⟩

theorem third (ac : Loose es L a c) (cd : Loose es L c d) (ch : Chain es a b c d)
    (cl : Clear es [a,b,c,d]) (nd : ¬path d c es) (aa : Outer.Trio es L a b d f P Q R)
    (no : NoSend L es c (fun i => (f = true ∧ Q i) ∨ R i))
    (all : ∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) (rev : ¬Points es L a c) :
    ∃ h z V W X, Third es L a b c d f h z P Q V W X :=
  third_of_edges ac cd ch.ac ch.ca ch.cd cl nd aa no all rev

end RA.Inner
