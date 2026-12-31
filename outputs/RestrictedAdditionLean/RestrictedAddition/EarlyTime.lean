import RestrictedAddition.EarlyDefs

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

private theorem swapLoose (h : Loose es L a b) : Loose es L b a :=
  ⟨h.hi,h.hf,(List.Perm.swap _ _ _).nodup h.nd,h.ho,h.hc⟩

theorem la (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    NoSend L es b (Late es L a ab) := by
  obtain ⟨lab, _⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  exact (d.r.tab.link lab (fun e => d.r.ba (pathOfEdge e))).late d.r.ba

theorem lb (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    NoSend L es a (Late es L b ab) := by
  obtain ⟨lab, _⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  obtain ⟨y,s,cut,h⟩ := d.r.tab
  obtain ⟨_,yl,_,last,_⟩ := h.resolve_left (fun e => d.miss (by rw [cut,e]; simp))
  exact Five.after_contact (I:=fun p => (p,b) ∉ ab) (swapLoose lab) cut yl
    (fun h => d.miss (d.r.onlyAB h)) last (fun _ h => h)

theorem lc (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    NoSend L es a (Late es L c ca) := by
  obtain ⟨_,lac,_⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  exact (d.r.tca.link (swapLoose lac) (fun e => d.r.ac (pathOfEdge e))).late d.r.ac

private theorem passTime {u : History} {i : Nat} (base : Loose es L b a)
    (time : AtTime es L a b u) (hi : i ∈ L) (ia : (i,a) ∈ u) :
    Zone es L b i ∨ D es b i := by
  by_cases z : Zone es L b i
  · exact .inl z
  refine .inr ⟨?_,fun h => z (area_parents hi trivial h)⟩
  obtain ⟨x,s,e,hx⟩ := time
  have ix : path i x es := by
    rw [e]
    exact join_path (pathOfEdge ia) (pathOfEdge List.mem_cons_self)
  rcases hx with rfl | ⟨_,xl,zone,_⟩
  · exact ix
  exact crosses base hi ((enter base.hc xl zone ix).resolve_left z)

theorem passA (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    ∀ i ∈ L, (i,a) ∈ ab → Zone es L b i ∨ D es b i := by
  obtain ⟨lab, _⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  exact fun _ hi => passTime (swapLoose lab) d.r.tab hi

theorem passB (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    ∀ i ∈ L, (i,b) ∈ ab → Zone es L c i ∨ D es c i := by
  obtain ⟨_,_,_,lcb⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  obtain ⟨x,s,ex,_⟩ := d.r.tab
  obtain ⟨y,r,ey,_⟩ := d.r.tbc
  have ha : List.IsPrefix ab es := ⟨_,ex.symm⟩
  have hb : List.IsPrefix bc es := ⟨_,ey.symm⟩
  rcases List.prefix_or_prefix_of_prefix ha hb with pre | pre
  · exact fun _ hi e => passTime lcb d.r.tbc hi (pre.subset e)
  exact (Nat.not_le_of_gt d.lt pre.length_le).elim

theorem passC (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    ∀ i ∈ L, (i,c) ∈ ca → Zone es L a i ∨ D es a i := by
  obtain ⟨_,lac,_⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  exact fun _ hi => passTime lac d.r.tca hi

private theorem lateInput (base : Loose es L a b) (u : History) :
    ∀ x ∈ L, Late es L a u x → ∀ i ∈ L, (i,x) ∈ es →
      Late es L a u i ∨ D es a i ∨ (i,a) ∈ u := by
  intro x hx z i hi e
  by_cases here : Late es L a u i
  · exact .inl here
  right
  by_cases ia : (i,a) ∈ u
  · exact .inr ia
  exact .inl ⟨crosses base hi (I:=fun p => (p,a) ∉ u) ⟨here,x,hx,z,e⟩,
    fun edge => here (area_parents hi ia edge)⟩

theorem lateB (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    ∀ x ∈ L, Late es L b ab x → ∀ i ∈ L, (i,x) ∈ es →
      Late es L b ab i ∨ D es b i ∨ (i,b) ∈ ab := by
  obtain ⟨_,_,lbc,_⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  exact lateInput lbc ab

theorem lateC (d : Data es L a b c t ab bc ca) (_k : Basic es L a b c t) :
    ∀ x ∈ L, Late es L c ca x → ∀ i ∈ L, (i,x) ∈ es →
      Late es L c ca i ∨ D es c i ∨ (i,c) ∈ ca := by
  obtain ⟨_,_,_,lcb⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  exact lateInput lcb ca

/-- When a contacts the cone of b without a direct a-to-b edge, the
contact vertex has an earlier witness. Every ordinary parent already
at a lies either in the early cone or in its incoming boundary. -/
theorem before (d : Data es L a b c t ab bc ca) (k : Basic es L a b c t) :
    ∀ i ∈ L, (i,a) ∈ ab → ∃ j ∈ L, (j,b) ∈ ab ∧ rank L i ≤ rank L j := by
  intro i hi ia
  obtain ⟨lab,_⟩ := Tour.loose_triple d.r.setup (D:=[]) (List.Perm.refl _)
  obtain ⟨y,s,cut,h⟩ := d.r.tab
  obtain ⟨_,yl,z,_⟩ := h.resolve_left (fun e => d.miss (by rw [cut,e]; simp))
  have ay : (a,y) ∈ es := by rw [cut]; simp
  have early : Area es L b (Parents ab b) y := by
    obtain ⟨u,v,p,e,hp,_,back⟩ := z
    refine ⟨u,v,p,e,hp,?_,back⟩
    apply Classical.byContradiction
    intro late
    exact lb d k y yl ⟨u,v,p,e,hp,late,back⟩ ay
  have iy : path i y es := by
    rw [cut]
    exact join_path (pathOfEdge ia) (pathOfEdge List.mem_cons_self)
  rcases enter lab.hc yl early iy with mem | ext
  · obtain ⟨u,v,p,e,hp,sel,back⟩ := mem
    exact ⟨p,hp,sel,k.back b (by simp) p hp i hi ⟨u,v,p,e,hp,rfl,back⟩⟩
  · obtain ⟨u,v,p,e,hp,sel,ip⟩ := area_ext_loose (swapLoose lab) hi ext
    exact ⟨p,hp,sel,Nat.le_of_lt (k.order i hi p hp (by rw [e]; simp [ip]))⟩

end RA.Early

