import RestrictedAddition.ReflexRegions

namespace RA.Reflex
open Gate Pair Grouped

variable {es l k : History} {L : List Nat} {a b c d t : Nat}
    {f h : Bool} {j : Target} {P Q R W X Y : Pred}

/-- Since d cannot reach c, the direct transfer b → c must occur before
d → b. Hence c, as well as b, is excluded from the late cones at d. -/
private theorem guard (db : Loose es L d b) (dc : Loose es L d c)
    (edge : (d,b) ∈ es) (next : (b,c) ∈ es)
    (nb : ¬path b d es) (nc : ¬path c d es) (dn : ¬path d c es) :
    ∃ k, List.IsPrefix k es ∧ Cargo es L d (Parents k d) (Knows es b) ∧
      NoSend L es b (Late es L d k) ∧ NoSend L es c (Late es L d k) := by
  obtain ⟨k,s,eq⟩ := List.append_of_mem edge
  have time : AtTime es L d b k := ⟨b,s,eq,.inl rfl⟩
  have link := time.link db (fun e => nb (pathOfEdge e))
  have ban := link.late nb
  have before : (b,c) ∈ k := by
    rw [eq] at next
    apply (List.mem_append.mp next).resolve_right
    intro after
    have ne : d ≠ b := db.hi _ edge
    have later := (List.mem_cons.mp after).resolve_left (by simp [ne.symm])
    apply dn
    rw [eq]
    exact join_path (pathRefl _ k)
      (show path d c ((d,b)::s) from .inr ⟨rfl,pathOfEdge later⟩)
  refine ⟨k,link.pre,cut_cargo db.hf eq,ban,?_⟩
  intro i hi area ci
  obtain ⟨u,v,p,e,_,np,x,hx,ax,cx⟩ := area_cross_loose dc nc hi area ci
  have fl : fresh (k ++ (d,b)::s) := eq ▸ db.hf
  have pd : (p,d) ∈ k ++ (d,b)::s := by rw [← eq,e]; simp
  have late := later_suffix fl (eq.symm.trans e) ((List.mem_append.mp pd).resolve_left np) cx
  have away : b ∉ L := (List.nodup_cons.mp (List.nodup_cons.mp db.nd).2).1
  apply ban x hx ax
  apply db.hc b x hx (fun e => away (e.symm ▸ hx))
  rw [eq]
  exact join_path (pathOfEdge before) (pathOfEdge late)

private theorem after_ac (ht : h = true) (hm : mid f h j = false) :
    j = .r ∨ (j = .q ∧ f = false) := by
  subst h
  cases j <;> cases f <;> simp [mid] at *

/-- Split D at the two cuts, in either chronological order. -/
private theorem separate (ldc : Loose es L d c)
    (da : ToA es L a b c d f j P Q R l)
    (kp : List.IsPrefix k es) (pass : Cargo es L d (Parents k d) (Knows es b))
    (mb : Miss es L d b k) (mc : Miss es L d c k) :
    ∃ h W X Y, Fourth es L a b c d f h j P Q R W X Y ∧
      ∀ i ∈ L, Zone es L d i → W i ∨ X i ∨ Y i := by
  classical
  let h := decide (List.IsPrefix l k)
  let I : Pred := fun i => (i,d) ∈ l ∧ (i,d) ∈ k
  let H : Pred := fun i => if h then (i,d) ∉ l ∧ (i,d) ∈ k else (i,d) ∈ l ∧ (i,d) ∉ k
  let N : Pred := fun i => (i,d) ∉ l ∧ (i,d) ∉ k
  let W := Area es L d I
  let X := Area es L d H
  let Y := Area es L d N
  let A := Arrive es a b c f j P Q R
  let C : Pred := fun i => path i b es
  let T : Pred := fun i => if h then C i else A i
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases ord : List.IsPrefix l k
    · have sub : (i,d) ∈ l → (i,d) ∈ k := fun hi => ord.subset hi
      simp [I,H,N,h,ord]
      grind
    · have sub : (i,d) ∈ k → (i,d) ∈ l :=
        fun hi => ((List.prefix_or_prefix_of_prefix da.pre kp).resolve_left ord).subset hi
      simp [I,H,N,h,ord]
      grind
  have cw : Control es L d I (fun i => C i ∧ A i) := by
    apply control ldc
    intro p hp sel u v eq i hi ip
    exact ⟨pass p hp sel.2 u v eq i hi ip,da.pass p hp sel.1 u v eq i hi ip⟩
  have cx : Control es L d H T := by
    apply control ldc
    intro p hp sel u v eq i hi ip
    by_cases first : h = true
    · simp only [H,ite_eq_left first] at sel
      rw [show T i = C i by simp [T,first]]
      exact pass p hp sel.2 u v eq i hi ip
    · simp only [H,ite_eq_right first] at sel
      rw [show T i = A i by simp [T,first]]
      exact da.pass p hp sel.1 u v eq i hi ip
  refine ⟨h,W,X,Y,⟨?_,cw.2,cx.2,fun _ hi ext => crosses ldc hi ext,?_,?_,?_,?_⟩,?_⟩
  · intro i hi edge
    rcases parts i with y | y | y
    · exact .inl (cw.1 i hi edge y)
    · exact .inr (.inl (cx.1 i hi edge y))
    · exact .inr (.inr ⟨area_parents hi y edge,pathOfEdge edge⟩)
  · rintro i hi (y|y|y) <;> exact area_nosend_loose ldc _ i hi y
  · rintro i hi (⟨ht,y⟩|y)
    · apply da.late i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp only [H,ite_eq_left ht] at sel
      exact sel.1
    · exact da.late i hi (area_mono (I:=N) (fun _ s => s.1) y)
  · rintro i hi (⟨hf,y⟩|y)
    · apply mb i hi
      refine area_mono (I:=H) ?_ y
      intro j sel
      simp [H,hf] at sel
      exact sel.2
    · exact mb i hi (area_mono (I:=N) (fun _ s => s.2) y)

  · rintro i hi (⟨midF,x⟩|y)
    · by_cases ht : h = true
      · have late : j = .r ∨ (j = .q ∧ f = false) := after_ac ht midF
        apply da.lateC late i hi
        refine area_mono (I:=H) ?_ x
        intro r sel
        simp [H,ht] at sel
        exact sel.1
      · apply mc i hi
        refine area_mono (I:=H) ?_ x
        intro r sel
        simp [H,ht] at sel
        exact sel.2
    · exact mc i hi (area_mono (I:=N) (fun _ s => s.2) y)
  · rintro i _ ⟨u,v,p,eq,hp,_,walk⟩
    rcases parts p with keep|keep|keep
    · exact .inl ⟨u,v,p,eq,hp,keep,walk⟩
    · exact .inr (.inl ⟨u,v,p,eq,hp,keep,walk⟩)
    · exact .inr (.inr ⟨u,v,p,eq,hp,keep,walk⟩)

/-- Use the final contact into D. If it lands in W, we inherit both
requirements of W. A contact in X first forces the middle flag. -/
private theorem paid {s r : History} {x : Nat}
    (cd : Loose es L c d) (dd : Fourth es L a b c d f h j P Q R W X Y)
    (eq : es = s ++ (c,x)::r) (hx : x ∈ L) (dest : W x ∨ X x ∨ Y x) :
    Cargo es L c (Parents s c) (Carry es a b c d f h j P Q R W X) := by
  have cx : (c,x) ∈ es := by rw [eq]; simp
  intro p hp sel u v cut i hi ip
  have reach := cut_cargo cd.hf eq p hp sel u v cut i hi ip
  have boundary {F : Pred} (fx : F x) (out : ¬ F i) : Ext L es F i :=
    ⟨out,x,hx,fx,cd.hc i x hx (fun e => out (e.symm ▸ fx)) reach⟩
  rcases dest with wx|xx|yx
  · by_cases wi : W i
    · by_cases m : mid f h j = true <;> simp [Carry,m,wi]
    obtain ⟨d1,b1,a1⟩ := dd.ew i hi (boundary wx wi)
    by_cases m : mid f h j = true <;> simp [Carry,m,d1,b1,a1]
  · have m : mid f h j = true := by
      cases no : mid f h j with
      | false => exact (dd.mc x hx (.inl ⟨no,xx⟩) cx).elim
      | true => rfl
    have ht : h = true := (Bool.and_eq_true _ _).mp m |>.1
    by_cases xi : X i
    · simp [Carry,m,xi]
    obtain ⟨d1,b1⟩ := dd.ex i hi (boundary xx xi)
    simp only [ht,ite_true] at b1
    simp [Carry,m,d1,b1]
  · exact (dd.mc x hx (.inr yx) cx).elim

theorem split (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d)
    (da : ToA es L a b c d f j P Q R l) (rev : ¬ Points es L d c) :
    ∃ h T V W X Y, Third es L a b c d f h j P Q R T V W X ∧
      Fourth es L a b c d f h j P Q R W X Y := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have cd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have dc := Outer.loose w (a:=d) (b:=c) (by simp) (by simp) (Ne.symm nd.2.2)
  have db := Outer.loose w (a:=d) (b:=b) (by simp) (by simp) (Ne.symm nd.2.1.2)
  have bd := Outer.no_back w cl (a:=d) (b:=b) (by simp) (by simp) ch.db
  have cd0 : ¬path c d es := fun p => ch.cd (cl c (by simp) d (by simp) nd.2.2 p)
  have dc0 : ¬path d c es := fun p => ch.dc (cl d (by simp) c (by simp) (Ne.symm nd.2.2) p)
  obtain ⟨k,pre,send,bban,cban⟩ := guard db dc ch.db ch.bc bd cd0 dc0
  obtain ⟨h,W,X,Y,dd,cover⟩ := separate dc da pre send bban cban
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = d ∧ Zone es L c e.2) ∨ (e.1 = c ∧ Zone es L d e.2))
  rcases last_match contact es with none | ⟨s,r,⟨v,x⟩,eq,⟨hx,hit⟩,final⟩
  · apply False.elim ∘ rev
    exact empty_cut ch.cd (.inl fun i hi z ci => none _ ci ⟨hi,.inr ⟨rfl,z⟩⟩)
  change v = d ∧ Zone es L c x ∨ v = c ∧ Zone es L d x at hit
  rcases hit with ⟨rfl,zc⟩ | ⟨vc,zd⟩
  · exact (rev (at_contact dc ch.cd eq (.inr ⟨hx,zc⟩)
      fun i hi z ci => final _ ci ⟨hi,.inr ⟨rfl,z⟩⟩)).elim
  subst v
  have link := contact_link cd ch.dc eq (.inr ⟨hx,zd⟩)
    (fun i hi z di => final _ di ⟨hi,.inl ⟨rfl,z⟩⟩)
  have cargo := paid cd dd eq hx (cover x hx zd)
  have info := Gate.control cd cargo
  refine ⟨h,Gate.Early es L c s,Late es L c s,W,X,Y,⟨?_,info.2,?_,?_,link.late dc0⟩,dd⟩
  · intro i hi edge
    by_cases early : (i,c) ∈ s
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · exact fun _ hi ext => crosses cd hi ext
  · rintro i hi (k|k) <;> exact area_nosend_loose cd _ i hi k

end RA.Reflex
