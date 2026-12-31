import RestrictedAddition

namespace RA.Fork
open Pair Gate Grouped

/-- The two missing pairs share an endpoint. No contact from d
lands in a c-region. If ac precedes ab, we also exclude contacts
into the late a-region cut at ac. -/
structure Access (es : History) (L : List Nat) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es
  guard : NoSend L es d (Zone es L c)
  rest : ∀ u v : History, es = u ++ (a,c)::v → (a,b) ∈ v → NoSend L es d (Late es L a u)

open Outer

variable {es l s : History} {L : List Nat} {a b c d : Nat}

/-- A contact with a late cone can be moved to the suffix. Any label
    necessarily carried by that contact must be allowed into the cone. -/
private theorem late_block {I : Pred} {x : Nat}
    (base : Loose es L a d) (hn : ¬path d a es) (e : es = l ++ s)
    (after : ∀ p, I p → (p,a) ∈ s)
    (away : x ∉ L) (carry : ∀ z ∈ L, (d,z) ∈ s → path x z es)
    (block : NoSend L es x (Area es L a I)) : NoSend L es d (Area es L a I) := by
  intro i hi ai di
  obtain ⟨u,v,p,ep,_,hp,z,hz,az,dz⟩ := area_cross_loose base hn hi ai di
  have fl : fresh (l ++ s) := e ▸ base.hf
  have late := later_suffix fl (e.symm.trans ep) (after _ hp) dz
  exact block z hz az (base.hc x z hz (fun ne => away (ne.symm ▸ hz)) (carry z hz late))

private theorem no_return {I : Pred} (ab : Loose es L a b)
    (e : es = l ++ (a,b)::s) (hn : ¬path b a es)
    (after : ∀ p, I p → (p,a) ∈ s) : NoSend L es b (Area es L a I) := by
  have away : a ∉ L := fun h => (List.nodup_cons.mp ab.nd).1 (List.mem_cons_of_mem _ h)
  have ne : a ≠ b := ab.hi (a,b) (by rw [e]; simp)
  apply late_block ab hn e (fun p h => List.mem_cons_of_mem _ (after p h)) away _
    (area_nosend_loose ab I)
  intro z _ bz
  have late := (List.mem_cons.mp bz).resolve_left (by simp [ne.symm])
  rw [e]
  exact join_path (pathRefl _ l)
    (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge late⟩)

private theorem before_transfer {u v : History} {p i : Nat}
    (hf : fresh es) (eq : es = l ++ (a,b)::s)
    (e : es = u ++ (p,a)::v) (pa : (p,a) ∈ l) (ip : (i,p) ∈ u) :
    path i a l := by
  have fl : fresh (l ++ (a,b)::s) := eq ▸ hf
  have sub := earlier_prefix fl (eq.symm.trans e) pa
  exact pathMono sub (join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self))

/-- The late region is protected either by an actual b → d transfer
    or by the explicit exclusion of contacts from d. -/
private theorem ordered (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (eq : es = l ++ (a,b)::s) (late : (a,c) ∈ s) (bd : (b,d) ∈ es ∨ NoSend L es d (Late es L a l))
    (nba : ¬path b a es) (nca : ¬path c a es) (nda : ¬path d a es) (nad : ¬path a d es) :
    ∃ P Q R, Trio es L a b c true P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  obtain ⟨u,v,esplit⟩ := List.append_of_mem late
  let w := l ++ (a,b)::u
  let P := Area es L a (Parents l a)
  let Q := Area es L a (Parents u a)
  let R := Area es L a (Parents v a)
  have eqc : es = w ++ (a,c)::v := by rw [eq,esplit]; simp [w]
  have nab : a ≠ b := ab.hi (a,b) (by rw [eq]; simp)
  have nac : a ≠ c := ac.hi (a,c) (by rw [eqc]; simp)
  have forbid {I : Pred} (after : ∀ p, I p → (p,a) ∈ s) :
      NoSend L es b (Area es L a I) ∧ NoSend L es d (Area es L a I) := by
    have ban := no_return ab eq nba after
    rcases bd with bd | miss
    case inr =>
      refine ⟨ban,?_⟩
      rintro i hi ⟨j,k,p,h,hp,sel,walk⟩
      have fr : fresh (l ++ (a,b)::s) := eq ▸ ab.hf
      have out : (p,a) ∉ l := fun m =>
        (List.pairwise_append.mp fr).2.2 _ m _ (List.mem_cons_of_mem _ (after _ sel)) |>.1 rfl
      exact miss i hi ⟨j,k,p,h,hp,out,walk⟩
    have before : (b,d) ∈ l := by
      rw [eq] at bd
      apply (List.mem_append.mp bd).resolve_right
      intro late'
      have h := (List.mem_cons.mp late').resolve_left (by simp [nab.symm])
      apply nad
      rw [eq]
      exact join_path (pathRefl _ l)
        (show path a d ((a,b)::s) from .inr ⟨rfl,pathOfEdge h⟩)
    have away := (List.nodup_cons.mp (List.nodup_cons.mp ab.nd).2).1
    refine ⟨ban,late_block ad nda eq (fun p h => List.mem_cons_of_mem _ (after p h)) away ?_ ban⟩
    intro z _ dz
    rw [eq]
    exact join_path (pathOfEdge before) (pathOfEdge dz)
  have us : u ⊆ s := fun _ h => by rw [esplit]; exact List.mem_append.mpr (.inl h)
  have vs : v ⊆ s := fun _ h => by
    rw [esplit]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  have uw : u.Sublist w := (List.Sublist.cons (a,b) (List.Sublist.refl u)).trans
    (List.sublist_append_right _ _)
  obtain ⟨bq,dq⟩ := forbid (I := Parents u a) (fun _ h => us h)
  obtain ⟨br,dr⟩ := forbid (I := Parents v a) (fun _ h => vs h)
  have cr : NoSend L es c R := no_return ac eqc nca (fun _ h => h)
  have mid {i : Nat} (h : path i a w) : path i a es ∧ path i c es := by
    rw [eqc]
    exact ⟨join_path h (pathRefl _ _),join_path h (pathOfEdge List.mem_cons_self)⟩
  have early {i : Nat} (h : path i a l) :
      path i a es ∧ path i b es ∧ path i c es := by
    rw [eq]
    exact ⟨join_path h (pathRefl _ _),join_path h (pathOfEdge List.mem_cons_self),
      join_path h (pathOfEdge (List.mem_cons_of_mem _ late))⟩
  have part {i : Nat} (e : (i,a) ∈ es) : (i,a) ∈ l ∨ (i,a) ∈ u ∨ (i,a) ∈ v := by
    simpa [eq,esplit,nab,nac] using e
  refine ⟨P,Q,R,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi e
    rcases part e with h | h | h
    · exact .inl ⟨area_parents hi h e,early (pathOfEdge h)⟩
    · exact .inr (.inl ⟨area_parents hi h e,mid (pathMono uw (pathOfEdge h))⟩)
    · exact .inr (.inr ⟨area_parents hi h e,pathOfEdge e⟩)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,pa,ip⟩ := area_ext_loose ab hi ext
    exact early (before_transfer ab.hf eq e pa ip)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,pa,ip⟩ := area_ext_loose ab hi ext
    exact mid (before_transfer ab.hf eqc e (uw.subset pa) ip)
  · intro i hi ext
    obtain ⟨_,_,_,e,_,_,ip⟩ := area_ext_loose ab hi ext
    rw [e]
    exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
  · rintro i hi (h|h|h) <;> exact area_nosend_loose ab _ i hi h
  · rintro i hi (⟨_,h⟩|h)
    · exact bq i hi h
    · exact br i hi h
  · rintro i hi (⟨e,_⟩|h)
    · contradiction
    · exact cr i hi h
  · rintro i hi (h|h)
    · exact dq i hi h
    · exact dr i hi h
  · rintro i _ ⟨j,k,p,e,pl,_,back⟩
    rcases part (i:=p) (by rw [e]; simp) with h | h | h
    · exact .inl ⟨j,k,p,e,pl,h,back⟩
    · exact .inr (.inl ⟨j,k,p,e,pl,h,back⟩)
    · exact .inr (.inr ⟨j,k,p,e,pl,h,back⟩)

theorem first (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (ch : Access es L a b c d) (cl : Clear es [a,b,c,d]) :
    ∃ f P Q R, Trio es L a b c f P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  have nab : a ≠ b := ab.hi _ ch.ab
  have nac : a ≠ c := ab.hi _ ch.ac
  have nbc : b ≠ c := ab.hi _ ch.bc
  have ne : a ≠ d := fun h => (List.nodup_cons.mp ad.nd).1 (List.mem_cons.mpr (.inl h))
  have nba : ¬path b a es := fun p =>
    fresh_asymm ab.hf nab ch.ab (cl b (by simp) a (by simp) nab.symm p)
  have nca : ¬path c a es := fun p =>
    fresh_asymm ab.hf nac ch.ac (cl c (by simp) a (by simp) nac.symm p)
  have nda : ¬path d a es := fun p => ch.da (cl d (by simp) a (by simp) ne.symm p)
  have nad : ¬path a d es := fun p => ch.ad (cl a (by simp) d (by simp) ne p)
  obtain ⟨l,s,e⟩ := List.append_of_mem ch.ab
  by_cases late : (a,c) ∈ s
  · exact ⟨true,ordered ab ac ad e late (.inl ch.bd) nba nca nda nad⟩
  · have early : (a,c) ∈ l := by simpa [e,nbc.symm,late] using ch.ac
    obtain ⟨u,v,h⟩ := List.append_of_mem early
    rw [h,List.append_assoc,List.cons_append] at e
    obtain ⟨P,Q,R,k,md,cover⟩ := ordered ac ab ad e (by simp) (.inr (ch.rest _ _ e (by simp))) nca nba nda nad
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
theorem last {es : History} {L : List Nat} {a b c d : Nat} {f : Bool} {P Q R : Pred}
    (ad : Loose es L a d) (ch : Access es L a b c d) (cl : Clear es [a,b,c,d])
    (aa : Trio es L a b c f P Q R) (no : NoSend L es d (fun i => Q i ∨ R i))
    (all : ∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) (rev : ¬Points es L a d) :
    ∃ X Y, Last es L a b c d P X Y := by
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
  have cargo : Cargo es L d (Parents l d) (Arrive es a b c P) := by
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

variable {t : Nat}

theorem order_caps (w : Setup es L [a,b,c,d] t) (h : Access es L a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 3 ∧ sends es [a,b,c,d] d ≤ 2 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.bc,rev h.bd,h.dc,h.ad,h.da,
    h.ab,h.ac,h.bc,h.bd,h.cd]

theorem score (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Access es L a b c d) :
    deg es a + deg es b + deg es c + deg es d ≤
      (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lac := loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1
  have lad := loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lbc := loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lbd := loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have miss := ch.guard
  by_cases pts : Points es L a d
  · exact Quad.Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) w
      ⟨direct lab ch.ab,direct lac ch.ac,pts,direct lbc ch.bc,direct lbd ch.bd,empty_cut ch.dc (.inl miss)⟩ cl
  obtain ⟨f,P,Q,R,aa,no,all⟩ := Fork.first lab lac lad ch cl
  obtain ⟨g,U,S,T,bb⟩ := two_out lbc lbd ch.bc ch.bd nd.2.2
    (no_back w cl (a:=b) (b:=c) (by simp) (by simp) ch.bc)
    (no_back w cl (a:=b) (b:=d) (by simp) (by simp) ch.bd)
  have lcd := loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have cc : Duo es L c d (fun _ => False) (Zone es L c) := by
    refine ⟨fun _ hi e => .inr ⟨area_parents hi trivial e,pathOfEdge e⟩,?_,
      fun _ hi ext => crosses lcd hi ext,?_,miss⟩
    · rintro _ _ ⟨_,_,_,h,_⟩; contradiction
    · rintro i hi (h|h)
      · contradiction
      · exact area_nosend_loose lcd _ i hi h
  obtain ⟨X,Y,dd⟩ := Fork.last lad ch cl aa no all pts
  obtain ⟨M,cert⟩ := assemble aa bb cc dd no
  exact pay w cert (Fork.order_caps w ch) (layer f g) (layer_mono f g) (layer_cap f g) (layer_point f g)

variable {g tail : History} {V T B : List Nat} {h : Nat}

private theorem split_old {u s : History} {e : Edge}
    (eq : g ++ tail = u ++ e::s) (no : e ∉ tail) :
    ∃ r, g = u ++ e::r ∧ s = r ++ tail := by
  rcases List.append_eq_append_iff.mp eq with ⟨v,_,ev⟩ | ⟨v,gv,ev⟩
  · exact (no (by rw [ev]; simp)).elim
  cases v with
  | nil => exact (no (by rw [← List.nil_append tail,← ev]; simp)).elim
  | cons f v =>
    obtain ⟨rfl,es⟩ := List.cons.inj ev
    exact ⟨v,gv,es⟩

/-- A walk starting in B cannot leave the original block. This also
locates the root transfer in g and recovers the same old suffix. -/
private theorem walk_old {u s : History} {x p : Nat}
    (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail) (old : ∀ i ∈ B, i ∈ T → i ∈ L)
    (eq : g ++ tail = u ++ (p,a)::s) (hp : p ∈ T)
    (xb : x ∈ B) (walk : Back (induced s T) p x) :
    ∃ r, g = u ++ (p,a)::r ∧ s = r ++ tail ∧ p ∈ L ∧ Back (induced r L) p x := by
  induction walk with
  | here =>
    obtain ⟨r,gr,sr⟩ := split_old eq (ft p xb a)
    exact ⟨r,gr,sr,old _ xb hp,.here⟩
  | @prev i j edge _ ih =>
    obtain ⟨ij,m⟩ := List.mem_filter.mp edge
    obtain ⟨il,jl⟩ := of_decide_eq_true m
    have sent : (i,j) ∈ g ++ tail := by
      rw [eq]
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ij))
    have jb := (gi _ ((List.mem_append.mp sent).resolve_right (ft i xb j))).2.1
    obtain ⟨r,gr,sr,pl,back⟩ := ih jb
    rw [sr] at ij
    exact ⟨r,gr,sr,pl,.prev (List.mem_filter.mpr
      ⟨(List.mem_append.mp ij).resolve_right (ft i xb j),
        decide_eq_true ⟨old _ xb il,old _ jb jl⟩⟩) back⟩

private theorem safe {I : Pred}
    (hi : inside V g) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (old : ∀ i ∈ V, i ∈ T → i ∈ L) (dv : d ∈ V) (m : NoSend L g d (Area g L a I)) :
    NoSend T (g++tail) d (Area (g++tail) T a I) := by
  rintro x hx ⟨u,v,p,eq,hp,ip,z⟩ dx
  have base := (List.mem_append.mp dx).resolve_right (ft d dv x)
  have xv : x ∈ V := (hi _ base).2.1
  obtain ⟨r,eqr,_,hpl,q⟩ := walk_old hi ft old eq hp xv z
  exact m x (old x xv hx) ⟨u,r,p,eqr,hpl,ip,q⟩ base

private theorem persist (hi : inside V g) (p : ([a,b,c,d]++L).Perm V)
    (w : Setup (g++tail) T [a,b,c,d] t) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (sh : Access g L a b c d) : Access (g++tail) T a b c d := by
  have old : ∀ i ∈ V, i ∈ T → i ∈ L := by
    intro i iv it
    exact (List.mem_append.mp (p.symm.subset iv)).resolve_left (fun ir =>
      (List.nodup_append.mp w.nd).2.2 i ir i it rfl)
  have av : a ∈ V := p.subset (by simp)
  have cv : c ∈ V := p.subset (by simp)
  have dv : d ∈ V := p.subset (by simp)
  refine ⟨List.mem_append_left _ sh.ab,List.mem_append_left _ sh.ac,List.mem_append_left _ sh.bc,
    List.mem_append_left _ sh.bd,?_,?_,?_,?_,safe hi ft old dv sh.guard,?_⟩
  · simp [sh.ad,ft a av]
  · simp [sh.da,ft d dv]
  · simp [sh.cd,ft c cv]
  · simp [sh.dc,ft d dv]
  intro u v eq e
  obtain ⟨r,sr,rfl⟩ := split_old eq (ft a av c)
  exact safe hi ft old dv (sh.rest u r sr ((List.mem_append.mp e).resolve_right (ft a av b)))

theorem overflow (nd : V.Nodup) (hi : inside V g) (hf : fresh g)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows g L)
    (cl : Clear g [a,b,c,d]) (sh : Access g L a b c d) :
    g.length ≤ unitBound V.length h + rowOverflow V g h := by
  obtain ⟨_,T,t,w,small,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  have clear : Clear (g++tail) [a,b,c,d] := by
    intro x hx y hy ne xy
    have xv := p.subset (List.mem_append_left L hx)
    exact List.mem_append.mpr (.inl (cl x hx y hy ne (Gate.restrict_path hi ft xv xy)))
  have due := score w clear (persist hi p w ft sh)
  have pay := room_finish w small
  rw [show [a,b,c,d].length = 4 from rfl,show unitBound 4 4 = 6 from rfl] at pay
  rw [List.map_append,List.sum_append,show [a,b,c,d].length = 4 from rfl] at cost
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at cost
  omega

/-- Four distinguished transfers, with all ordinary inputs to A
preceding A's transfer to C and no ordinary inputs to C. -/
structure Shape (es : History) (L : List Nat) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es
  empty : ∀ i ∈ L, (i,c) ∉ es
  early : ∃ u v, es = u ++ (a,c)::v ∧ ∀ i ∈ L, (i,a) ∉ v

theorem Shape.access (hf : fresh g) (hi : inside V g) (ch : Shape g L a b c d) :
    Access g L a b c d := by
  refine ⟨ch.ab,ch.ac,ch.bc,ch.bd,ch.ad,ch.da,ch.cd,ch.dc,?_,?_⟩
  · rintro _ _ ⟨u,v,p,e,hp,_,_⟩
    exact (ch.empty p hp (by rw [e]; simp)).elim
  · rintro u v eq _ i _ ⟨j,k,p,e,hp,out,_⟩
    obtain ⟨l,s,ecut,early⟩ := ch.early
    have ne : a ≠ c := (hi _ ch.ac).2.2
    have pa : (p,a) ∈ g := by rw [e]; simp
    have old : (p,a) ∈ l := by simpa [ecut,ne,early p hp] using pa
    apply False.elim
    apply out
    rcases List.append_eq_append_iff.mp (ecut.symm.trans eq) with ⟨z,hz,_⟩ | ⟨z,hz,ez⟩
    · rw [hz]
      exact List.mem_append_left _ old
    cases z with
    | nil => simpa [hz] using old
    | cons x z =>
      have ehead := (List.cons.inj ez).1
      have fr : fresh (l ++ (a,c)::s) := ecut ▸ hf
      have left : (a,c) ∈ l := by rw [hz,← ehead]; simp
      exact ((List.pairwise_append.mp fr).2.2 _ left _ List.mem_cons_self).1 rfl |>.elim

theorem overflow_shape (nd : V.Nodup) (hi : inside V g) (hf : fresh g)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows g L)
    (cl : Clear g [a,b,c,d]) (sh : Shape g L a b c d) :
    g.length ≤ unitBound V.length h + rowOverflow V g h :=
  overflow nd hi hf pos p hc cl (sh.access hf hi)

variable {n m : Nat}

private theorem of_rows (hi : inside (List.range n) es) (hr : RowBound n m es)
    (pay : es.length ≤ unitBound (List.range n).length m + rowOverflow (List.range n) es m) :
    es.length ≤ unitBound n m := by
  have each : (List.range n).map (fun i => width (List.range n) es i - m) =
      (List.range n).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi'
    exact Nat.sub_eq_zero_of_le
      ((width_spec List.nodup_range hi hi').mpr (hr i (List.mem_range.mp hi')))
  simpa [rowOverflow,each,List.map_const',List.sum_replicate_nat] using pay

theorem uniform {n m a b c d : Nat} {L : List Nat} {es : History}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (p : ([a,b,c,d]++L).Perm (List.range n)) (hc : CleanRows es L)
    (cl : Clear es [a,b,c,d]) (sh : Shape es L a b c d) :
    es.length ≤ unitBound n m := by
  exact of_rows hi hr (overflow_shape List.nodup_range hi hf hm p hc cl sh)

end RA.Fork

#print axioms RA.Fork.overflow
#print axioms RA.Fork.overflow_shape
#print axioms RA.Fork.uniform

namespace RA.Boundary
open Grouped Gate Pair

/-- A legal equality case with exactly four transfers among the four
exceptional rows. The missing pairs are {1,5} and {0,5}. -/
def forced : History :=
  [(4,2),(7,2),(4,7),(6,7),(4,6),(8,6),(5,6),(3,4),(3,9),(3,7),(1,4),
   (5,3),(1,3),(0,6),(8,4),(0,4),(9,1),(0,9),(5,9),(8,3),(0,3),
   (2,5),(0,2),(8,2),(8,5),(8,9),(8,0),(1,0),(8,7),(1,8)]

structure Tight (es : History) : Prop where
  legal : Legal (List.range 10) 5 (fun _ => 1) es
  rows : RowBound 10 5 es
  exc : exceptions 10 es = [0,1,5,8]
  size : (exceptions 10 es).length = 4
  hidden : indirect es (exceptions 10 es) = 0
  four : (induced es (exceptions 10 es)).length = 4
  strong : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent es x y
  forward : ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent (forwardOnly es) x y
  length : es.length = 30
  tight : es.length = unitBound 10 5
  greedy_eq : es.length = greedy 10 5 (fun _ => 1)

private theorem static_of_path {es walk : History} {x y : Nat}
    (sub : walk ⊆ es) (p : path x y walk) : Back es y x := by
  induction walk generalizing x with
  | nil =>
    change x = y at p
    subst x
    exact .here
  | cons e walk ih =>
    obtain ⟨he,hsub⟩ := List.cons_subset.mp sub
    rcases p with p | ⟨rfl,p⟩
    · exact ih hsub p
    · exact .prev he (ih hsub p)

/-- The same two spanning trees work for both static graphs. -/
private theorem spans {es : History} (out inn : History)
    (sub : ∀ e ∈ out ++ inn, e ∈ es)
    (hub : ∀ i ∈ List.range 10, reaches 0 i out = true ∧ reaches i 0 inn = true) :
    ∀ x ∈ List.range 10, ∀ y ∈ List.range 10, SameComponent es x y := by
  have fo : out ⊆ es := fun _ e => sub _ (List.mem_append_left _ e)
  have bi : inn ⊆ es := fun _ e => sub _ (List.mem_append_right _ e)
  have link (i : Nat) (hi : i ∈ List.range 10) : SameComponent es 0 i :=
    ⟨static_of_path fo ((reaches_spec _ _ _).mp (hub i hi).1),
     static_of_path bi ((reaches_spec _ _ _).mp (hub i hi).2)⟩
  intro x hx y hy
  obtain ⟨ox,xo⟩ := link x hx
  obtain ⟨oy,yo⟩ := link y hy
  exact ⟨oy.trans xo,ox.trans yo⟩

theorem forced_edges : induced forced [0,1,5,8] = [(8,5),(8,0),(1,0),(1,8)] := by
  decide +kernel

theorem forced_tight : Tight forced := by
  let out : History := [(0,6),(0,4),(0,2),(2,5),(5,3),(5,9),(6,7),(9,1),(1,8)]
  let inn : History := [(3,9),(4,7),(6,7),(7,2),(2,5),(5,9),(9,1),(1,0),(8,0)]
  have sub : ∀ e ∈ out ++ inn, e ∈ forwardOnly forced := by
    unfold out inn
    decide +kernel
  have hub : ∀ i ∈ List.range 10, reaches 0 i out = true ∧ reaches i 0 inn = true := by
    unfold out inn
    decide +kernel
  have hi : inside (List.range 10) forced := by unfold inside; decide +kernel
  have hf : fresh forced := by unfold fresh; decide +kernel
  have hs : safe 5 (fun _ => 1) forced := by simp only [forced,safe]; decide +kernel
  have exc : exceptions 10 forced = [0,1,5,8] := by decide +kernel
  have eq : forced.length = unitBound 10 5 := by decide +kernel
  refine ⟨⟨hi,hf,hs⟩,(checkRows_spec hi).mp ?_,exc,by rw [exc]; rfl,?_,?_,
    spans out inn (fun e h => (List.mem_filter.mp (sub e h)).1) hub,
    spans out inn sub hub,rfl,eq,eq.trans (greedy_const_one 10 5).symm⟩
  · decide +kernel
  · rw [exc]
    decide +kernel
  · rw [exc,forced_edges]
    rfl

/-- A walk from 9 to an ordinary input of 5 cannot start.
The only transfer out of 9 goes to the exceptional row 1. -/
private theorem outside : ¬Zone forced [2,3,4,6,7,9] 5 9 := by
  rintro ⟨l,s,p,eq,_,_,walk⟩
  change Back (induced s [2,3,4,6,7,9]) p 9 at walk
  cases walk with
  | here =>
    have input : (9,5) ∈ forced := by rw [eq]; simp
    exact (show (9,5) ∉ forced by decide +kernel) input
  | @prev _ y edge _ =>
    obtain ⟨e,m⟩ := List.mem_filter.mp edge
    have old : (9,y) ∈ forced := by
      rw [eq]
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ e))
    have no : ∀ i ∈ [2,3,4,6,7,9], (9,i) ∉ forced := by decide +kernel
    exact no y (of_decide_eq_true m).2 old

/-- Any cut for 1 → 5 would have to precede 9 → 1 because 9 reaches
neither 5 nor its ordinary cone. Then the contact 5 → 9 is forbidden. -/
theorem forced_no_points : ¬Points forced [2,3,4,6,7,9] 1 5 := by
  rintro ⟨l,g⟩
  have hn : ¬path 5 1 forced := fun p =>
    (show reaches 5 1 forced ≠ true by decide +kernel) ((reaches_spec _ _ _).mpr p)
  have h9 : 9 ∈ [2,3,4,6,7,9] := by decide
  have input : (9,1) ∈ forced := by decide
  have early : (9,1) ∈ l := by
    apply Classical.byContradiction
    intro late
    exact g.late hn 9 h9 (area_parents h9 late input) (by decide)
  obtain ⟨u,v,e⟩ := List.append_of_mem input
  have carry {x : Nat} (cargo : Cargo forced [2,3,4,6,7,9] 1 (Parents l 1) (Knows forced x)) :
      reaches 9 x forced = true :=
    (reaches_spec _ _ _).mpr (cargo 9 h9 early u v e 9 h9 (pathRefl 9 u))
  rcases g.pass with direct | ⟨x,hx,zone,cargo⟩
  · exact (show reaches 9 5 forced ≠ true by decide +kernel) (carry direct)
  · have only : ∀ i ∈ [2,3,4,6,7,9], reaches 9 i forced = true → i = 9 := by decide +kernel
    exact outside (only x hx (carry cargo) ▸ zone)

/-- The contact 0 → 2 similarly prevents 5 from pointing to 0.
There is no ordinary input to 0, so its cone is empty. -/
theorem forced_no_reverse : ¬Points forced [2,3,4,6,7,9] 5 0 := by
  rintro ⟨l,g⟩
  have hn : ¬path 0 5 forced := fun p =>
    (show reaches 0 5 forced ≠ true by decide +kernel) ((reaches_spec _ _ _).mpr p)
  have h2 : 2 ∈ [2,3,4,6,7,9] := by decide
  have input : (2,5) ∈ forced := by decide
  have early : (2,5) ∈ l := by
    apply Classical.byContradiction
    intro late
    exact g.late hn 2 h2 (area_parents h2 late input) (by decide)
  obtain ⟨u,v,e⟩ := List.append_of_mem input
  rcases g.pass with direct | ⟨x,_,⟨r,s,p,eq,hp,_,_⟩,_⟩
  · have h := direct 2 h2 early u v e 2 h2 (pathRefl 2 u)
    exact (show reaches 2 0 forced ≠ true by decide +kernel) ((reaches_spec _ _ _).mpr h)
  · have no : ∀ i ∈ [2,3,4,6,7,9], (i,0) ∉ forced := by decide +kernel
    exact no p hp (by rw [eq]; simp)

/-- No exceptional row can occur first. The three later rows each
have an incoming direct transfer and 1 cannot point to 5. -/
theorem forced_not_transitive :
    ¬Quad.Transitive forced [2,3,4,6,7,9] (exceptions 10 forced) := by
  rw [forced_tight.exc]
  rintro ⟨a,b,c,d,perm,o⟩
  have first (i : Nat) (hi : i ∈ [0,1,5,8]) (ne : i ≠ a) :
      Points forced [2,3,4,6,7,9] a i := by
    have mem := perm.symm.subset hi
    simp [ne] at mem
    rcases mem with rfl | rfl | rfl
    · exact o.ab
    · exact o.ac
    · exact o.ad
  have mem : a ∈ [0,1,5,8] := perm.subset List.mem_cons_self
  simp at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (Exists.choose_spec (first 1 (by decide) (by decide))).rev (by decide)
  · exact forced_no_points (first 5 (by decide) (by decide))
  · exact (Exists.choose_spec (first 8 (by decide) (by decide))).rev (by decide)
  · exact (Exists.choose_spec (first 1 (by decide) (by decide))).rev (by decide)

/-- In fact all four links of the forced cycle exist. Use the ordinary
topological order to construct them and then restore the numerical order. -/
theorem forced_cycle :
    Points forced [2,3,4,6,7,9] 1 8 ∧ Points forced [2,3,4,6,7,9] 8 0 ∧
    Points forced [2,3,4,6,7,9] 0 5 ∧ Points forced [2,3,4,6,7,9] 5 1 := by
  let L : List Nat := [3,4,6,7,2,9]
  let T : List Nat := [2,3,4,6,7,9]
  have p : T.Perm L := by unfold T L; decide
  have ho : L.Pairwise (fun x y => (y,x) ∉ forced) := by unfold L; decide +kernel
  obtain ⟨hi,hf,_⟩ := forced_tight.legal
  have reg : ∀ y ∈ L, y < 10 ∧ regular 10 forced y = true := by unfold L; decide +kernel
  have clean : CleanRows forced L :=
    fun x y h => (regular_spec hi (reg y h).1).mp (reg y h).2 x
  have base {a b : Nat} (nd : (a::b::L).Nodup) : Loose forced L a b :=
    ⟨fun _ e => (hi _ e).2.2,hf,nd,ho,clean⟩
  have restore {a b : Nat} (pt : Points forced L a b) : Points forced T a b := by
    have area (v : Nat) (I : Pred) : Area forced T v I = Area forced L v I := by
      funext x
      change (∃ u s j, forced = u ++ (j,v)::s ∧ j ∈ T ∧ I j ∧ Back (induced s T) j x) =
        (∃ u s j, forced = u ++ (j,v)::s ∧ j ∈ L ∧ I j ∧ Back (induced s L) j x)
      simp only [Quad.induced_perm _ p,p.mem_iff]
    obtain ⟨l,e⟩ := pt
    refine ⟨l,e.pre,e.rev,?_,?_⟩
    · simpa only [Miss,NoSend,area,p.mem_iff] using e.late
    · simpa only [Cargo,Zone,area,p.mem_iff] using e.pass
  refine ⟨restore (direct (base ?_) ?_),restore (direct (base ?_) ?_),
    ?_,?_⟩
  · unfold L; decide
  · decide
  · unfold L; decide
  · decide
  · rcases points_total (base (a:=0) (b:=5) (by unfold L; decide))
        (base (by unfold L; decide)) with h | h
    · exact restore h
    · exact (forced_no_reverse (restore h)).elim
  · rcases points_total (base (a:=1) (b:=5) (by unfold L; decide))
        (base (by unfold L; decide)) with h | h
    · exact (forced_no_points (restore h)).elim
    · exact restore h

end RA.Boundary


#print axioms RA.Boundary.forced_edges
#print axioms RA.Boundary.forced_tight
#print axioms RA.Boundary.forced_no_points
#print axioms RA.Boundary.forced_no_reverse
#print axioms RA.Boundary.forced_not_transitive
#print axioms RA.Boundary.forced_cycle

namespace RA.Boundary
open Pair

def strictCheck (g : History) : List Nat → List Nat → List Nat → Bool
  | [], X, Y => decide (X = [] ∨ Y = [] ∨ (induced g X).length +
      (induced g Y).length + (X.map (width Y g)).sum < g.length)
  | a::v, X, Y => strictCheck g v (X++[a]) Y && strictCheck g v X (Y++[a])

def Strict (g : History) (X Y : List Nat) :=
  X = [] ∨ Y = [] ∨ (induced g X).length + (induced g Y).length +
    (X.map (width Y g)).sum < g.length

theorem checked {V X Y : List Nat} {g : History}
    (b : strictCheck g V X Y) (p : Nat → Bool) :
    Strict g (X++V.filter p) (Y++V.filter (fun i => !(p i))) := by
  induction V generalizing X Y with
  | nil =>
    simp only [List.filter_nil,List.append_nil]
    unfold Strict
    exact of_decide_eq_true b
  | cons a v ih =>
    obtain ⟨r,s⟩ := Bool.and_eq_true _ _ |>.mp b
    cases h : p a
    · simpa [List.filter_cons,h] using ih s
    · simpa [List.filter_cons,h] using ih r

theorem strict_all {V X Y : List Nat} {g : History} (nd : V.Nodup)
    (b : strictCheck g V [] []) (part : (Y++X).Perm V) (nx : X ≠ []) (ny : Y ≠ []) :
    (induced g X).length + (induced g Y).length + (X.map (width Y g)).sum < g.length := by
  let p := fun i => decide (i ∈ X)
  obtain ⟨dy,dx,dis⟩ := List.nodup_append.mp (part.symm.nodup nd)
  have yes : X.Perm (V.filter p) := by
    apply (List.perm_ext_iff_of_nodup dx (nd.filter _)).mpr
    intro i
    simp only [List.mem_filter,p,decide_eq_true_eq,← part.mem_iff,List.mem_append]
    grind
  have no : Y.Perm (V.filter (fun i => !(p i))) := by
    apply (List.perm_ext_iff_of_nodup dy (nd.filter _)).mpr
    intro i
    simp [p,← part.mem_iff]
    exact ⟨fun h => ⟨.inl h,fun u => dis i h i u rfl⟩,fun h => h.1.resolve_right h.2⟩
  have a := checked b p
  simp only [List.nil_append,Strict] at a
  have l (i) : width (V.filter (fun i => !(p i))) g i = width Y g i :=
    (no.filter _).length_eq.symm
  have funEq : width (V.filter (fun i => !(p i))) g = width Y g := funext l
  rw [← Quad.induced_perm g yes,← Quad.induced_perm g no,funEq,
    ← (yes.map (width Y g)).sum_nat] at a
  rcases a with zero | zero | q
  · have := yes.length_eq
    rw [zero,List.length_nil] at this
    exact False.elim (nx (List.length_eq_zero_iff.mp this))
  · have := no.length_eq
    rw [zero,List.length_nil] at this
    exact False.elim (ny (List.length_eq_zero_iff.mp this))
  · exact q

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem five_cuts {X Y : List Nat} (part : (Y++X).Perm (List.range 10))
    (nx : X ≠ []) (ny : Y ≠ []) :
    (induced Quad.forced X).length + (induced Quad.forced Y).length +
      (X.map (width Y Quad.forced)).sum < Quad.forced.length :=
  strict_all List.nodup_range (by decide +kernel) part nx ny

theorem forced_cuts {X Y : List Nat} (part : (Y++X).Perm (List.range 10))
    (nx : X ≠ []) (ny : Y ≠ []) :
    (induced forced X).length + (induced forced Y).length +
      (X.map (width Y forced)).sum < forced.length :=
  strict_all List.nodup_range (by decide +kernel) part nx ny

end RA.Boundary
#print axioms RA.Boundary.forced_cuts
#print axioms RA.Boundary.five_cuts


namespace RA.Boundary
open Grouped Pair Gate

theorem fork_shape : Fork.Shape forced [2,3,4,6,7,9] 1 8 0 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,[(4,2),(7,2),(4,7),(6,7),(4,6),(8,6),(5,6),(3,4),(3,9),(3,7),(1,4),(5,3),(1,3),(0,6),(8,4),(0,4),(9,1),(0,9),(5,9),(8,3),(0,3),(2,5),(0,2),(8,2),(8,5),(8,9),(8,0)],
    [(8,7),(1,8)],rfl,?_⟩
  all_goals decide +kernel

/-- The uniform estimate comes from the four-edge theorem, with no use
of the computed length or the equality field. -/
theorem via_fork : forced.length ≤ unitBound 10 5 := by
  let L := [2,3,4,6,7,9]
  obtain ⟨hi,hf,_⟩ := forced_tight.legal
  have reg : ∀ y ∈ L, y < 10 ∧ regular 10 forced y = true := by unfold L; decide +kernel
  have clean : CleanRows forced L :=
    fun x y h => (regular_spec hi (reg y h).1).mp (reg y h).2 x
  have eq := forced_tight.exc
  have p : [1,8,0,5].Perm (exceptions 10 forced) := by rw [eq]; decide
  exact Fork.uniform (by decide) hi hf forced_tight.rows (by unfold L; decide)
    clean (clear_perm p (Quad.clear_zero forced_tight.hidden)) fork_shape

end RA.Boundary

#print axioms RA.Boundary.fork_shape
#print axioms RA.Boundary.via_fork
