import RestrictedAddition.DiamondMiddle

namespace RA.Diamond
open Pair Gate Grouped

variable {es l s : History} {L : List Nat} {a b c d : Nat}

/-- The two cones of a direct cut also cover every point of the zone,
    even when different roots witness membership in the two cones. -/
private theorem duo (base : Loose es L a b) (eq : es = l ++ (a,b)::s)
    (no : ¬path b a es) :
    Outer.Duo es L a b (Gate.Early es L a l) (Late es L a l) ∧
    (∀ i ∈ L, Zone es L a i → Gate.Early es L a l i ∨ Late es L a l i) := by
  have ab : (a,b) ∈ es := by rw [eq]; simp
  have ne : a ≠ b := base.hi _ ab
  have link : Link es L a b l := by
    apply contact_link base (fresh_asymm base.hf ne ab) eq (.inl rfl)
    intro z hz area bz
    have az : a ≠ z := fun h =>
      (List.nodup_cons.mp base.nd).1 (List.mem_cons_of_mem _ (h.symm ▸ hz))
    apply area_nosend_loose base _ z hz area
    apply base.hc a z hz az
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge bz⟩)
  have info := Gate.control (L:=L) base (cut_cargo base.hf eq)
  refine ⟨⟨?_,info.2,fun _ hi ext => crosses base hi ext,?_,link.late no⟩,?_⟩
  · intro i hi edge
    by_cases early : (i,a) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · rintro i hi (h | h) <;> exact area_nosend_loose base _ i hi h
  · rintro i _ ⟨j,k,p,e,hp,_,walk⟩
    by_cases early : (p,a) ∈ l
    · exact .inl ⟨j,k,p,e,hp,early,walk⟩
    · exact .inr ⟨j,k,p,e,hp,early,walk⟩

/-- Work in the order a → b before a → c. Since a cannot reach d,
    the transfer b → d precedes a → b and excludes d from all later
    a cones. -/
private theorem ordered (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (eq : es = l ++ (a,b)::s) (late : (a,c) ∈ s) (bd : (b,d) ∈ es)
    (nba : ¬path b a es) (nca : ¬path c a es) (nda : ¬path d a es) (nad : ¬path a d es) :
    ∃ P Q R, Outer.Trio es L a b c true P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  obtain ⟨u,v,esplit⟩ := List.append_of_mem late
  let k := l ++ (a,b)::u
  have ec : es = k ++ (a,c)::v := by rw [eq,esplit]; simp [k]
  have sub : l ⊆ k := fun _ h => List.mem_append_left _ h
  have nab : a ≠ b := ab.hi (a,b) (by rw [eq]; simp)
  obtain ⟨bb,cover⟩ := duo ab eq nba
  obtain ⟨cc,_⟩ := duo ac ec nca
  have before : (b,d) ∈ l := by
    rw [eq] at bd
    apply (List.mem_append.mp bd).resolve_right
    intro after
    have h := (List.mem_cons.mp after).resolve_left (by simp [nab.symm])
    apply nad
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a d ((a,b)::s) from .inr ⟨rfl,pathOfEdge h⟩)
  have ban : NoSend L es d (Late es L a l) := by
    intro i hi ai di
    obtain ⟨j,r,p,e,_,out,z,hz,az,dz⟩ := area_cross_loose ad nda hi ai di
    have fl : fresh (l ++ (a,b)::s) := eq ▸ ab.hf
    have pa : (p,a) ∈ l ++ (a,b)::s := by rw [← eq,e]; simp
    have send := later_suffix fl (eq.symm.trans e) ((List.mem_append.mp pa).resolve_left out) dz
    have bz : b ≠ z := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp ab.nd).2).1 (h.symm ▸ hz)
    apply bb.md z hz az
    apply ab.hc b z hz bz
    rw [eq]
    exact join_path (pathOfEdge before) (pathOfEdge send)
  let I : Pred := fun i => (i,a) ∉ l ∧ (i,a) ∈ k
  let P := Gate.Early es L a l
  let Q := Area es L a I
  let R := Late es L a k
  have lateA (i : Nat) (e : Q i ∨ R i) : Late es L a l i := by
    rcases e with y | y
    · exact area_mono (I:=I) (fun _ h => h.1) y
    · exact area_mono (I:=fun p => (p,a) ∉ k) (fun _ h m => h (sub m)) y
  have cp : Control es L a (Parents l a) (fun i => path i b es ∧ path i c es) := by
    apply control ab
    intro p hp sel j r e i hi ip
    exact ⟨cut_cargo ab.hf eq p hp sel j r e i hi ip,
      cut_cargo ac.hf ec p hp (sub sel) j r e i hi ip⟩
  have cq : Control es L a I (Knows es c) := by
    apply control ac
    intro p hp sel
    exact cut_cargo ac.hf ec p hp sel.2
  refine ⟨P,Q,R,⟨?_,cp.2,cq.2,cc.ew,?_,?_,?_⟩,fun i hi e => ban i hi (lateA i e),?_⟩
  · intro i hi e
    by_cases p : (i,a) ∈ l
    · exact .inl (cp.1 i hi e p)
    by_cases q : (i,a) ∈ k
    · exact .inr (.inl (cq.1 i hi e ⟨p,q⟩))
    · exact .inr (.inr ⟨area_parents hi q e,pathOfEdge e⟩)
  · rintro i hi (h|h|h) <;> exact area_nosend_loose ab _ i hi h
  · intro i hi h
    exact bb.md i hi (lateA i (h.imp_left And.right))
  · rintro i hi (⟨h,_⟩|r)
    · contradiction
    · exact cc.md i hi r
  · intro i hi zone
    rcases cover i hi zone with p | ⟨j,r,x,e,hx,out,walk⟩
    · exact .inl p
    by_cases q : (x,a) ∈ k
    · exact .inr (.inl ⟨j,r,x,e,hx,⟨out,q⟩,walk⟩)
    · exact .inr (.inr ⟨j,r,x,e,hx,q,walk⟩)

private theorem first (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (nbc : b ≠ c) (ch : Shape es a b c d) (cl : Clear es [a,b,c,d]) :
    ∃ f P Q R, Outer.Trio es L a b c f P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  have nab : a ≠ b := ab.hi _ ch.ab
  have nac : a ≠ c := ab.hi _ ch.ac
  have ne : a ≠ d := fun h => (List.nodup_cons.mp ad.nd).1 (List.mem_cons.mpr (.inl h))
  have nba : ¬path b a es := fun p =>
    fresh_asymm ab.hf nab ch.ab (cl b (by simp) a (by simp) nab.symm p)
  have nca : ¬path c a es := fun p =>
    fresh_asymm ab.hf nac ch.ac (cl c (by simp) a (by simp) nac.symm p)
  have nda : ¬path d a es := fun p => ch.da (cl d (by simp) a (by simp) ne.symm p)
  have nad : ¬path a d es := fun p => ch.ad (cl a (by simp) d (by simp) ne p)
  obtain ⟨l,s,e⟩ := List.append_of_mem ch.ab
  by_cases late : (a,c) ∈ s
  · exact ⟨true,ordered ab ac ad e late ch.bd nba nca nda nad⟩
  · have early : (a,c) ∈ l := by simpa [e,nbc.symm,late] using ch.ac
    obtain ⟨u,v,h⟩ := List.append_of_mem early
    rw [h,List.append_assoc,List.cons_append] at e
    obtain ⟨P,Q,R,k,md,cover⟩ := ordered ac ab ad e (by simp) ch.cd nca nba nda nad
    refine ⟨false,P,Q,R,⟨?_,?_,k.eq,k.er,k.ma,?_,?_⟩,md,cover⟩
    · intro i hi pi
      rcases k.pa i hi pi with ⟨p,x,z,y⟩ | r
      · exact .inl ⟨p,x,y,z⟩
      · exact .inr r
    · intro i hi ext
      obtain ⟨x,z,y⟩ := k.ep i hi ext
      exact ⟨x,y,z⟩
    · simpa using k.mc
    · simpa using k.mb

/-- If the missing outer pair cannot point forward, its last contact
comes from d and enters the early region P of a. It splits the inputs
of d into those covered through P and those protected from a. -/
private theorem last {f : Bool} {P Q R : Pred}
    (ad : Loose es L a d) (ch : Shape es a b c d) (cl : Clear es [a,b,c,d])
    (aa : Outer.Trio es L a b c f P Q R) (no : NoSend L es d (fun i => Q i ∨ R i))
    (all : ∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) (rev : ¬Points es L a d) :
    ∃ X Y, Outer.Last es L a b c d P X Y := by
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Zone es L d e.2) ∨ (e.1 = d ∧ Zone es L a e.2))
  rcases last_match contact es with none | ⟨l,s,⟨v,x⟩,eq,⟨hx,h⟩,final⟩
  · apply False.elim ∘ rev
    exact empty_cut ch.da (.inl fun i hi z di => none _ di ⟨hi,.inr ⟨rfl,z⟩⟩)
  change v = a ∧ Zone es L d x ∨ v = d ∧ Zone es L a x at h
  rcases h with ⟨rfl,zd⟩ | ⟨vd,za⟩
  · exact (rev (at_contact ad ch.da eq (.inr ⟨hx,zd⟩)
      fun i hi z di => final _ di ⟨hi,.inr ⟨rfl,z⟩⟩)).elim
  subst v
  have da : Loose es L d a :=
    ⟨ad.hi,ad.hf,(List.Perm.swap d a L).nodup ad.nd,ad.ho,ad.hc⟩
  have dx : (d,x) ∈ es := by rw [eq]; simp
  have px : P x := (all x hx za).resolve_right (fun qr => no x hx qr dx)
  have link := contact_link da ch.ad eq (.inr ⟨hx,za⟩)
    (fun i hi z ai => final _ ai ⟨hi,.inl ⟨rfl,z⟩⟩)
  have ne : a ≠ d := fun e =>
    (List.nodup_cons.mp ad.nd).1 (List.mem_cons.mpr (.inl e))
  have blocked : ¬path a d es :=
    fun p => ch.ad (cl a (by simp) d (by simp) ne p)
  have cargo : Cargo es L d (Parents l d) (Outer.Arrive es a b c P) := by
    intro p hp sel u r cut i hi ip
    have reach := cut_cargo ad.hf eq p hp sel u r cut i hi ip
    by_cases inside : P i
    · exact .inl inside
    have ix : i ≠ x := fun e => inside (e.symm ▸ px)
    exact .inr (aa.ep i hi ⟨inside,x,hx,px,ad.hc i x hx ix reach⟩)
  have info := Gate.control da cargo
  refine ⟨Gate.Early es L d l,Late es L d l,?_,info.2,?_,?_,link.late blocked⟩
  · intro i hi edge
    by_cases early : (i,d) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · exact fun _ hi ext => crosses da hi ext
  · intro i hi h
    rcases h with h | h <;> exact area_nosend_loose da _ i hi h

theorem build {t : Nat} (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (rev : ¬Points es L a d) (bc : Points es L b c) :
    ∃ f g P Q R U S T V W X Y,
      Outer.Trio es L a b c f P Q R ∧ Middle es L b c d g U S T V W ∧
      Outer.Duo es L c d V W ∧ Outer.Last es L a b c d P X Y ∧
      NoSend L es d (fun i => Q i ∨ R i) := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lac := Outer.loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1
  have lad := Outer.loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have dc := Outer.no_back w cl (a:=c) (b:=d) (by simp) (by simp) ch.cd
  obtain ⟨f,P,Q,R,aa,no,all⟩ := first lab lac lad nd.2.1.1 ch cl
  obtain ⟨X,Y,dd⟩ := last lad ch cl aa no all rev
  obtain ⟨k,u,cut⟩ := List.append_of_mem ch.cd
  obtain ⟨cc,cover⟩ := duo lcd cut dc
  obtain ⟨g,U,S,T,bb⟩ := middle w cl ch bc cover
  exact ⟨f,g,P,Q,R,U,S,T,_,_,X,Y,aa,bb,cc,dd,no⟩

end RA.Diamond
