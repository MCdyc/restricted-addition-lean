import RestrictedAddition.FiveTime

namespace RA.Five
open Pair Grouped Gate

variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

private theorem via_time {v s : History} {i p x : Nat} (hf : fresh es)
    (cut : es = ca ++ (c,x)::s) (ear : (p,c) ∈ ca)
    {u : History} (eq : es = u ++ (p,c)::v) (ip : path i p u) :
    path i c ca := by
  have inc := earlier_prefix (show fresh (ca++(c,x)::s) from cut ▸ hf) (cut.symm.trans eq) ear
  exact pathMono inc (join_path ip (pathOfEdge List.mem_cons_self))

private theorem on_time {s : History} {x i : Nat} (cut : es = ca ++ (c,x)::s)
    (ip : path i c ca) : path i x es := by
  rw [cut]
  exact join_path ip (pathOfEdge List.mem_cons_self)

theorem after_contact {l s : History} {x : Nat} {I : Pred}
    (base : Loose es L a c) (cut : es = l ++ (c,x)::s)
    (xl : x ∈ L) (hn : ¬path c a es)
    (last : NoSend L s c (Zone es L a)) (late : ∀ j, I j → (j,a) ∉ l) :
    NoSend L es c (Area es L a I) := by
  intro i hi z ci
  obtain ⟨u,v,p,eq,_,sel,y,hy,ar,cy⟩ := area_cross_loose base hn hi z ci
  have ax : a ≠ x := fun h => (List.nodup_cons.mp base.nd).1
    (List.mem_cons_of_mem _ (h.symm ▸ xl))
  have later : (p,a) ∈ s := by
    have mem : (p,a) ∈ l ++ (c,x)::s := by rw [← cut,eq]; simp
    have h := (List.mem_append.mp mem).resolve_left (late p sel)
    exact (List.mem_cons.mp h).resolve_left (by simp [ax])
  have e : es = (l++[(c,x)])++s := by simp [cut]
  have sy := later_suffix (show fresh ((l++[(c,x)])++s) from e ▸ base.hf)
    (e.symm.trans eq) later cy
  exact last y hy (area_mono (fun _ _ => trivial) ar) sy

theorem classify (r : Residue es L a b c t ab bc ca) (e : Link es L a b ab)
    (f : Link es L c a ca) :
    (Cargo es L c (Parents ca c)
      (Send false es a b (Early es L a ab) (Late es L a ab) (Zone es L b))) ∨
    (ab.length < ca.length ∧ ¬path b c ca ∧ Cargo es L c (Parents ca c)
      (Send true es a b (Early es L a ab) (Late es L a ab) (Zone es L b))) := by
  have w := r.setup
  obtain ⟨lab,lac,lbc,lcb⟩ := Tour.loose_triple w (D:=[]) (List.Perm.refl _)
  have lba : Loose es L b a :=
    ⟨lab.hi,lab.hf,(List.Perm.swap _ _ _).nodup lab.nd,lab.ho,lab.hc⟩
  have diff := r.tca.distinct r.tab (fun h => (List.nodup_cons.mp lac.nd).1 (by simp [h]))
  have early : ∀ i ∈ L, path i a ab → path i b es ∨ Zone es L b i := by
    intro i hi ha
    obtain ⟨y,v,cut,hy⟩ := r.tab
    have iy := on_time cut ha
    rcases hy with rfl | ⟨_,hl,z,_⟩
    · exact .inl iy
    rcases enter w.hc hl z iy with mem | ext
    · exact .inr mem
    exact .inl (crosses lba hi ext)
  obtain ⟨x,s,cut,hx⟩ := r.tca
  have pass {p i : Nat} {u v : History} (sel : Parents ca c p)
      (eq : es = u ++ (p,c)::v) (ip : path i p u) : path i x es :=
    on_time cut (via_time w.hf cut sel eq ip)
  rcases hx with eqx | ⟨miss,xl,zone,last,_⟩
  · subst x
    by_cases lt : ca.length < ab.length
    · left
      intro p _ sel u v eq i hi ip
      have inAB := r.tca.prior e.pre lt (by rw [cut]; simp)
      obtain ⟨k,hk⟩ := e.pre
      have inc := earlier_prefix (show fresh (ab++k) from hk.symm ▸ w.hf) (hk.trans cut) inAB
      have atA : path i a ab := pathMono inc (join_path (via_time w.hf cut sel eq ip)
        (pathOfEdge List.mem_cons_self))
      exact Or.inr ⟨pass sel eq ip,early i hi atA⟩
    · exact .inr ⟨by omega,fun h => r.ba (on_time cut h),
        fun _ _ sel _ _ eq _ _ ip => Or.inr (pass sel eq ip)⟩
  by_cases px : Early es L a ab x
  · left
    have ctrl := control lab (toC lab lba e)
    intro p _ sel u v eq i hi ip
    exact (enter w.hc xl px (pass sel eq ip)).imp_right (ctrl.2 i hi)
  have qx : Late es L a ab x := by
    obtain ⟨u,v,p,eq,hp,_,back⟩ := zone
    exact ⟨u,v,p,eq,hp,fun h => px ⟨u,v,p,eq,hp,h,back⟩,back⟩
  have after : ab.length < ca.length := by
    apply Nat.lt_of_not_ge
    intro le
    have sub : ca ⊆ ab := by
      rcases List.prefix_or_prefix_of_prefix e.pre f.pre with pre | pre
      · have := pre.length_le
        omega
      · exact pre.subset
    have nh : ¬path c a es := fun h => miss (r.onlyCA h)
    exact after_contact (I:=fun p => (p,a) ∉ ab) lac cut xl nh last
      (fun _ no h => no (sub h)) x xl qx (by rw [cut]; simp)
  have nb : b ≠ x := fun h => (List.nodup_cons.mp lbc.nd).1
    (List.mem_cons_of_mem _ (h.symm ▸ xl))
  refine .inr ⟨after,fun h => e.late r.ba x xl qx (w.hc b x xl nb (on_time cut h)),?_⟩
  intro p _ sel u v eq i hi ip
  exact (enter w.hc xl qx (pass sel eq ip)).imp_right (crosses lab hi)

end RA.Five
