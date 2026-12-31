import RestrictedAddition.FanFirst
import RestrictedAddition.FanRegions

namespace RA.Fan
open Pair Gate Grouped

variable {es k l s : History} {L : List Nat} {a b c d t : Nat} {f : Bool} {P Q R : Pred}

/-- A contact in a late cone can be witnessed by a contact after its cut. -/
private theorem moved {i : Nat} (ad : Loose es L a d) (nda : ¬path d a es)
    (e : es = l ++ s) (hi : i ∈ L) (z : Gate.Late es L a l i) (di : (d,i) ∈ es) :
    ∃ y ∈ L, Gate.Late es L a l y ∧ (d,y) ∈ s := by
  obtain ⟨u,v,p,ep,_,np,y,hy,zy,dy⟩ := area_cross_loose ad nda hi z di
  have fl : fresh (l ++ s) := e ▸ ad.hf
  have pa : (p,a) ∈ l ++ s := by rw [← e,ep]; simp
  exact ⟨y,hy,zy,later_suffix fl (e.symm.trans ep) ((List.mem_append.mp pa).resolve_left np) dy⟩

private theorem shrink (sub : k ⊆ l) {i : Nat} (z : Gate.Late es L a l i) :
    Gate.Late es L a k i :=
  area_mono (I:=fun p => (p,a) ∉ l) (fun _ h mem => h (sub mem)) z

/-- After the prefix k only contacts aimed at the late part of A matter.
An even later A-contact into D would already give the forward link. -/
theorem choose_back (ad : Loose es L a d)
    (mad : (a,d) ∉ es) (mda : (d,a) ∉ es) (nda : ¬path d a es) (nad : ¬path a d es)
    (rev : ¬Points es L a d) (e : es = k ++ s)
    (hit : ¬NoSend L es d (Gate.Late es L a k)) :
    ∃ l x, k ⊆ l ∧ List.IsPrefix l es ∧ Miss es L d a l ∧ x ∈ L ∧
      Gate.Late es L a k x ∧ (d,x) ∈ es ∧ Cargo es L d (Parents l d) (Knows es x) := by
  let contact := fun g : Edge => g.2 ∈ L ∧
    ((g.1 = a ∧ Zone es L d g.2) ∨ (g.1 = d ∧ Gate.Late es L a k g.2))
  rcases last_match contact s with none | ⟨u,v,⟨r,x⟩,eq,⟨hx,h⟩,final⟩
  · apply False.elim ∘ hit
    intro i hi z di
    obtain ⟨y,hy,zy,dy⟩ := moved ad nda e hi z di
    exact none _ dy ⟨hy,.inr ⟨rfl,zy⟩⟩
  have cut : es = (k++u) ++ (r,x)::v := by rw [e,eq,List.append_assoc]
  have sub : k ⊆ k ++ u := (List.prefix_append k u).subset
  change r = a ∧ Zone es L d x ∨ r = d ∧ Gate.Late es L a k x at h
  rcases h with ⟨ra,zd⟩ | ⟨rd,za⟩
  · subst r
    apply False.elim ∘ rev
    refine ⟨k++u,⟨_,cut.symm⟩,mda,?_,.inr ⟨x,hx,zd,cut_cargo ad.hf cut⟩⟩
    intro _ i hi z di
    obtain ⟨y,hy,zy,dy⟩ := moved ad nda cut hi z di
    have ne : (d,y) ≠ (a,x) := by
      intro same
      exact (List.nodup_cons.mp ad.nd).1
        (List.mem_cons.mpr (.inl (congrArg Prod.fst same.symm)))
    exact final _ ((List.mem_cons.mp dy).resolve_left ne) ⟨hy,.inr ⟨rfl,shrink sub zy⟩⟩
  subst r
  have da : Loose es L d a :=
    ⟨ad.hi,ad.hf,(List.Perm.swap d a L).nodup ad.nd,ad.ho,ad.hc⟩
  have zone : Zone es L a x := area_mono (fun _ _ => trivial) za
  have link := contact_link da mad cut (.inr ⟨hx,zone⟩)
    (fun i hi z ai => final _ ai ⟨hi,.inl ⟨rfl,z⟩⟩)
  exact ⟨k++u,x,sub,link.pre,link.late nad,hx,za,by rw [cut]; simp,cut_cargo ad.hf cut⟩

/-- After A has transferred to C, any late C-contact would carry A to
the same ordinary destination, contradicting the exclusion of A. -/
theorem exclude_c (dc : Loose es L d c) (ncd : ¬path c d es)
    (away : a ∉ L) (pre : List.IsPrefix l es) (ac : (a,c) ∈ l)
    (miss : Miss es L d a l) : NoSend L es c (Gate.Late es L d l) := by
  obtain ⟨v,e⟩ := pre
  intro i hi z ci
  obtain ⟨y,hy,zy,cy⟩ := moved dc ncd e.symm hi z ci
  apply miss y hy zy
  apply dc.hc a y hy (fun eq => away (eq.symm ▸ hy))
  rw [← e]
  exact join_path (pathOfEdge ac) (pathOfEdge cy)

private theorem reached {A : Pred} {x i : Nat} (ad : Loose es L a d)
    (hx : x ∈ L) (ax : A x) (p : path i x es) : A i ∨ Ext L es A i := by
  by_cases h : A i
  · exact .inl h
  · have ix : i ≠ x := fun e => h (e.symm ▸ ax)
    exact .inr ⟨h,x,hx,ax,ad.hc i x hx ix p⟩

/-- If D meets Q, take a contact strictly after the transfer from A to C.
Otherwise all contacts into the cone of A land in P. -/
theorem back (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d)
    (sp : Split es L a b c d f P Q R) (rev : ¬Points es L a d) :
    ∃ z l, ToA es L a b c d f z P Q l ∧
      ((f || z) = true → NoSend L es d (fun i => Q i ∨ R i)) ∧
      ((f || z) = false → NoSend L es c (Gate.Late es L d l)) := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ad := Outer.loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have nda : ¬path d a es := fun p => ch.da (cl d (by simp) a (by simp) (Ne.symm nd.1.2.2) p)
  have nad : ¬path a d es := fun p => ch.ad (cl a (by simp) d (by simp) nd.1.2.2 p)
  by_cases no : NoSend L es d (fun i => Q i ∨ R i)
  · have hit : ¬NoSend L es d (Gate.Late es L a []) := by
      intro h
      exact rev (empty_cut ch.da (.inl (fun i hi z =>
        h i hi (area_mono (fun _ _ => List.not_mem_nil) z))))
    obtain ⟨l,x,_,pre,miss,hx,zx,dx,pass⟩ :=
      choose_back ad ch.ad ch.da nda nad rev (s:=es) rfl hit
    have zone : Zone es L a x := area_mono (fun _ _ => trivial) zx
    have px := (sp.cover x hx zone).resolve_right (fun e => no x hx e dx)
    refine ⟨true,l,⟨pre,miss,?_⟩,fun _ => no,by simp⟩
    intro p hp sel u v cut i hi ip
    have reach := pass p hp sel u v cut i hi ip
    simpa [Inner.Arrive] using (reached ad hx px reach).imp_right (sp.tri.ep i hi)
  have nf : f = false := Bool.eq_false_iff.mpr (by
    intro eq
    apply no
    intro i hi h
    exact sp.ban i hi (h.imp_left (fun q => ⟨eq,q⟩)))
  obtain ⟨k,s,e,left,right⟩ := sp.mid nf
  let r := k ++ [(a,c)]
  have cut : es = r ++ s := by rw [e]; simp [r]
  have hit : ¬NoSend L es d (Gate.Late es L a r) := by
    intro h
    apply no
    rintro i hi (q | ri)
    · apply h i hi
      refine area_mono (I:=fun p => (p,a) ∉ k) ?_ (left i hi q)
      intro p late
      simp [r,late,nd.1.2.1]
    · exact sp.ban i hi (.inr ri)
  obtain ⟨l,x,sub,pre,miss,hx,zx,dx,pass⟩ := choose_back ad ch.ad ch.da nda nad rev cut hit
  have qx := (right x hx (shrink (List.prefix_append k [(a,c)]).subset zx)).resolve_right
    (fun rx => sp.ban x hx (.inr rx) dx)
  have dc := Outer.loose w (a:=d) (b:=c) (by simp) (by simp) (Ne.symm nd.2.2)
  have ncd : ¬path c d es := fun p => ch.cd (cl c (by simp) d (by simp) nd.2.2 p)
  have away : a ∉ L := fun h => (List.nodup_cons.mp ad.nd).1 (List.mem_cons_of_mem _ h)
  have ac : (a,c) ∈ l := sub (by simp [r])
  refine ⟨false,l,⟨pre,miss,?_⟩,by simp [nf],fun _ => exclude_c dc ncd away pre ac miss⟩
  intro p hp sel u v eq i hi ip
  have reach := pass p hp sel u v eq i hi ip
  simpa [Inner.Arrive,nf] using (reached ad hx qx reach).imp_right (sp.tri.eq i hi)

end RA.Fan
