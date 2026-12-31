import RestrictedAddition.FanRegions

namespace RA.Fan
open Gate Grouped Pair

variable {es l : History} {L : List Nat} {a b c d t : Nat} {f z : Bool} {P Q : Pred}

private theorem defineD (dc : Loose es L d c) (da : ToA es L a b c d f z P Q l) :
    EndD es L a b c d f z P Q (Gate.Early es L d l) (Late es L d l) := by
  have info := Gate.control dc da.pass
  refine ⟨?_,info.2,fun _ hi ext => crosses dc hi ext,?_,da.late⟩
  · intro i hi edge
    by_cases early : (i,d) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · rintro i hi (h|h) <;> exact area_nosend_loose dc _ i hi h

private theorem land {X Y : Pred} {x : Nat} {s r : History}
    (cd : Loose es L c d) (dd : EndD es L a b c d f z P Q X Y)
    (eq : es = s ++ (c,x)::r) (hx : x ∈ L) (dest : X x ∨ Y x)
    (ban : (f || z) = false → NoSend L es c Y) :
    ∃ h, Cargo es L c (Parents s c) (Carry es a b c d f h z P Q X Y) ∧
      ((f || z) = false → h = true) := by
  rcases dest with px | py
  · refine ⟨true,?_,fun _ => rfl⟩
    intro p hp sel u v cut i hi ip
    have reach := cut_cargo cd.hf eq p hp sel u v cut i hi ip
    change X i ∨ _
    by_cases inside : X i
    · exact .inl inside
    have ix : i ≠ x := fun e => inside (e.symm ▸ px)
    exact .inr (dd.ex i hi ⟨inside,x,hx,px,cd.hc i x hx ix reach⟩)
  · refine ⟨false,?_,?_⟩
    · intro p hp sel u v cut i hi ip
      have reach := cut_cargo cd.hf eq p hp sel u v cut i hi ip
      change Y i ∨ _
      by_cases inside : Y i
      · exact .inl inside
      have ix : i ≠ x := fun e => inside (e.symm ▸ py)
      exact .inr (dd.ey i hi ⟨inside,x,hx,py,cd.hc i x hx ix reach⟩)
    · exact fun neg => (ban neg x hx py (by rw [eq]; simp)).elim

/-- If d cannot point to c, use the final contact from c into the
d-region. A contact in the late part is impossible in the Q case. -/
theorem turn (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d)
    (da : ToA es L a b c d f z P Q l) (rev : ¬Points es L d c)
    (ban : (f || z) = false → NoSend L es c (Late es L d l)) :
    ∃ h V W X Y, Through es L a b c d f h z P Q V W X Y ∧
      EndD es L a b c d f z P Q X Y ∧ ((f || z) = false → h = true ∧ NoSend L es c Y) := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have cd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have dc := Outer.loose w (a:=d) (b:=c) (by simp) (by simp) (Ne.symm nd.2.2)
  have dd := defineD dc da
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = d ∧ Zone es L c e.2) ∨ (e.1 = c ∧ Zone es L d e.2))
  rcases last_match contact es with none | ⟨s,r,⟨v,x⟩,eq,⟨hx,h⟩,final⟩
  · apply False.elim ∘ rev
    exact empty_cut ch.cd (.inl fun i hi z ci => none _ ci ⟨hi,.inr ⟨rfl,z⟩⟩)
  change v = d ∧ Zone es L c x ∨ v = c ∧ Zone es L d x at h
  rcases h with ⟨rfl,zc⟩ | ⟨vc,zd⟩
  · exact (rev (at_contact dc ch.cd eq (.inr ⟨hx,zc⟩)
      fun i hi z ci => final _ ci ⟨hi,.inr ⟨rfl,z⟩⟩)).elim
  subst v
  have link := contact_link cd ch.dc eq (.inr ⟨hx,zd⟩)
    (fun i hi z di => final _ di ⟨hi,.inl ⟨rfl,z⟩⟩)
  have blocked : ¬path d c es :=
    fun p => ch.dc (cl d (by simp) c (by simp) (Ne.symm nd.2.2) p)
  have dest : Gate.Early es L d l x ∨ Gate.Late es L d l x := by
    obtain ⟨u,v,j,ej,hj,_,walk⟩ := zd
    by_cases sel : (j,d) ∈ l
    · exact .inl ⟨u,v,j,ej,hj,sel,walk⟩
    · exact .inr ⟨u,v,j,ej,hj,sel,walk⟩
  obtain ⟨h,cargo,ok⟩ := land cd dd eq hx dest ban
  have info := Gate.control cd cargo
  refine ⟨h,Gate.Early es L c s,Late es L c s,_,_,⟨?_,info.2,?_,?_,link.late blocked⟩,dd,
    fun q => ⟨ok q,ban q⟩⟩
  · intro i hi edge
    by_cases early : (i,c) ∈ s
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · exact fun _ hi ext => crosses cd hi ext
  · rintro i hi (k|k) <;> exact area_nosend_loose cd _ i hi k

end RA.Fan
