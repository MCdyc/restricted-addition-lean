import RestrictedAddition.SpireDuel
import RestrictedAddition.ApexChain

namespace RA.Spire
open Pair Gate Grouped Tail

variable {es l k s u : History} {L : List Nat} {a b c d x : Nat} {f z : Bool} {I Q R F : Pred}

structure Initial (es : History) (L : List Nat) (a b c d : Nat) (f z : Bool)
    (I Q R : Pred) : Prop where
  aa : Trio es L a b c f (Area es L a I) Q R
  dr : NoSend L es d (fun i => (z = true ∧ Q i) ∨ R i)
  ok : z = true ∨ f = true
  send : ∃ v, Slice es L d a v (ToA es a b c z (Area es L a I) Q)
  pass : Cargo es L a I (fun i => path i b es ∧ path i c es)
  front : ∀ i ∈ L, Parents es a i → ¬I i →
    (Q i ∧ path i a es ∧ path i (if f then c else b) es) ∨ (R i ∧ path i a es)

/-- When a→c is an actual transfer but a cannot reach d, c→d comes
    first. A later d contact would thus give a forbidden c contact. -/
theorem protect (ac : Loose es L a c) (ad : Loose es L a d)
    (eq : es = k ++ (a,c)::s) (cd : (c,d) ∈ es)
    (nad : ¬path a d es) (nda : ¬path d a es) (mc : Miss es L a c k) :
    Miss es L a d k := by
  have first : (c,d) ∈ k := by
    rw [eq] at cd
    apply (List.mem_append.mp cd).resolve_right
    intro after
    have ne := ac.hi _ (show (a,c) ∈ es by rw [eq]; simp)
    have later := (List.mem_cons.mp after).resolve_left (by simp [Ne.symm ne])
    apply nad
    rw [eq]
    exact join_path (pathRefl _ k)
      (show path a d ((a,c)::s) from .inr ⟨rfl,pathOfEdge later⟩)
  intro i hi area di
  obtain ⟨w,r,p,root,_,np,y,hy,late,dy⟩ := area_cross_loose ad nda hi area di
  have fl : fresh (k ++ (a,c)::s) := eq ▸ ac.hf
  have mem : (p,a) ∈ k ++ (a,c)::s := by rw [← eq,root]; simp
  have send := later_suffix fl (eq.symm.trans root) ((List.mem_append.mp mem).resolve_left np) dy
  have away : c ≠ y := fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp ac.nd).2).1 (e.symm ▸ hy)
  apply mc y hy late
  apply ac.hc c y hy away
  rw [eq]
  exact join_path (pathOfEdge first) (pathOfEdge send)

theorem reverse_loose (ab : Loose es L a b) : Loose es L b a :=
  ⟨ab.hi,ab.hf,(List.Perm.swap b a L).nodup ab.nd,ab.ho,ab.hc⟩

private theorem extend_ban (ban : Miss es L a b l) (sub : l ⊆ k) : Miss es L a b k :=
  fun i hi area => ban i hi (area_mono (I:=fun p => (p,a) ∉ k) (fun _ h m => h (sub m)) area)

private theorem front (e : Slice es L a c k (Knows es c)) (ac : Loose es L a c) (l : History) :
    ∀ i ∈ L, Parents es a i → ¬((i,a) ∈ l ∧ (i,a) ∈ k) →
      (Between es L a l k i ∧ path i a es ∧ path i c es) ∨
        (Late es L a k i ∧ path i a es) := by
  intro i hi edge no
  by_cases sel : (i,a) ∈ k
  · have car := (control ac e.pass).1 i hi edge sel
    exact .inl ⟨area_parents hi ⟨fun m => no ⟨m,sel⟩,sel⟩ edge,car.2⟩
  · exact .inr ⟨area_parents hi sel edge,pathOfEdge edge⟩

private theorem at_first (ad : Loose es L a d)
    (nad : ¬path a d es) (nda : ¬path d a es) (rev : ¬Points es L a d)
    (ml : Miss es L a d l) (mk : Miss es L a d k)
    (aa : Trio es L a b c f (Start es L a l k) Q R) :
    ∃ v, Slice es L d a v (ToA es a b c true (Start es L a l k) Q) := by
  have da := reverse_loose ad
  obtain ⟨v,r,y,eq,hy,q,ban⟩ := Apex.forced_contact da (fun e => nda (pathOfEdge e))
      (fun e => nad (pathOfEdge e)) nad rev
  have dy : (d,y) ∈ es := by rw [eq]; simp
  have py := (cover q k).resolve_right (fun h => mk y hy h dy)
  have sy := (earlier py l).resolve_right (fun h =>
    ml y hy (area_mono (I:=fun p => (p,a) ∉ l ∧ (p,a) ∈ k) (fun _ m => m.1) h) dy)
  exact ⟨v,⟨_,eq.symm⟩,ban,aim da hy sy aa.ep (cut_cargo ad.hf eq)⟩

theorem initial (ab : Loose es L a b) (ac : Loose es L a c)
    (ad : Loose es L a d) (db : Loose es L d b)
    (eab : es = l ++ (a,b)::u) (eac : es = k ++ (a,c)::s)
    (cd : (c,d) ∈ es) (nba : ¬path b a es) (nca : ¬path c a es)
    (nad : ¬path a d es) (nda : ¬path d a es) (nbd : ¬path b d es)
    (rev : ¬Points es L a d) :
    ∃ f z I Q R, Initial es L a b c d f z I Q R := by
  have x := actual_cut ab eab nba
  have y := actual_cut ac eac nca
  have mk := protect ac ad eac cd nad nda y.ban
  rcases List.prefix_or_prefix_of_prefix x.pre y.pre with lk | kl
  · let I : Pred := fun i => (i,a) ∈ l ∧ (i,a) ∈ k
    have aa := truncate ab x y (extend_ban x.ban lk.subset)
    have pass : Cargo es L a I (fun i => path i b es ∧ path i c es) := by
      intro p hp sel j r cut i hi ip
      exact ⟨x.pass p hp sel.1 j r cut i hi ip,y.pass p hp sel.2 j r cut i hi ip⟩
    rcases Apex.reverse_cut ad db eab (fun e => nda (pathOfEdge e)) nad nbd nda rev
        with ml | ⟨v,r,i,eq,hi,late,ban,_⟩
    · refine ⟨true,true,I,_,_,aa,?_,.inl rfl,at_first ad nad nda rev ml mk aa,pass,front y ac l⟩
      rintro i hi (⟨_,q⟩|p)
      · exact ml i hi (area_mono (I:=fun p => (p,a) ∉ l ∧ (p,a) ∈ k) (fun _ m => m.1) q)
      · exact mk i hi p
    · have di : (d,i) ∈ es := by rw [eq]; simp
      have qi : Between es L a l k i := by
        obtain ⟨j,w,p,cut,hp,np,walk⟩ := late
        have sel : (p,a) ∈ k := Classical.byContradiction fun h => mk i hi
          ⟨j,w,p,cut,hp,h,walk⟩ di
        exact ⟨j,w,p,cut,hp,⟨np,sel⟩,walk⟩
      refine ⟨true,false,I,_,_,aa,?_,.inr rfl,⟨v,⟨_,eq.symm⟩,ban,?_⟩,pass,front y ac l⟩
      · simpa [Miss,Late] using mk
      · exact aim (reverse_loose ad) hi qi aa.eq (cut_cargo ad.hf eq)
  · let I : Pred := fun i => (i,a) ∈ k ∧ (i,a) ∈ l
    have h := truncate ac y x (extend_ban y.ban kl.subset)
    have aa : Trio es L a b c false (Start es L a k l) (Between es L a k l) (Late es L a l) := by
      refine ⟨?_,?_,h.eq,h.er,h.ma,?_,?_⟩
      · intro i hi edge
        rcases h.pa i hi edge with ⟨p,t,m,n⟩|r
        · exact .inl ⟨p,t,n,m⟩
        · exact .inr r
      · intro i hi ext
        obtain ⟨p,m,n⟩ := h.ep i hi ext
        exact ⟨p,n,m⟩
      · simpa using h.mc
      · simpa using h.mb
    have ml := extend_ban mk kl.subset
    refine ⟨false,true,I,_,_,aa,?_,.inl rfl,at_first ad nad nda rev mk ml aa,?_,front x ab k⟩
    · rintro i hi (⟨_,q⟩|p)
      · exact mk i hi (area_mono (I:=fun p => (p,a) ∉ k ∧ (p,a) ∈ l) (fun _ m => m.1) q)
      · exact ml i hi p
    · intro p hp sel j r cut i hi ip
      exact ⟨x.pass p hp sel.2 j r cut i hi ip,y.pass p hp sel.1 j r cut i hi ip⟩

end RA.Spire
