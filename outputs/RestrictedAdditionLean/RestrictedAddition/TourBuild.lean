import RestrictedAddition.TourDefs
import RestrictedAddition.TriSplit
import RestrictedAddition.TourSource

namespace RA.Tour
open Pair Grouped

variable {es : History} {L : List Nat} {a b c : Nat}

/-- The inputs of a are divided by its two transmissions. The middle
    interval carries a label to the later recipient. -/
private structure FirstSplit (es : History) (L : List Nat) (a b c : Nat)
    (f : Bool) (P Q R : Pred) : Prop where
  parent : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ path i c es) ∨
    (Q i ∧ path i a es ∧ path i (if f then c else b) es) ∨ (R i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es
  eq : ∀ i ∈ L, Ext L es Q i → path i a es ∧ path i (if f then c else b) es
  er : ∀ i ∈ L, Ext L es R i → path i a es
  ma : NoSend L es a (fun i => P i ∨ Q i ∨ R i)
  bq : f = true → ¬path b a es → NoSend L es b Q
  br : ¬path b a es → NoSend L es b R
  cq : f = false → (¬path c a es ∨ ¬path c b es) → NoSend L es c Q
  cr : ¬path c a es → NoSend L es c R

private theorem first_split (lab : Loose es L a b) (lac : Loose es L a c)
    (ab : (a,b) ∈ es) (ac : (a,c) ∈ es) (ne : b ≠ c) :
    ∃ f P Q R, FirstSplit es L a b c f P Q R := by
  obtain ⟨l,s,e⟩ := List.append_of_mem ab
  by_cases late : (a,c) ∈ s
  · obtain ⟨P,Q,R,pr,ep,eq,er,ma,bq,br,cr⟩ := split_source lab lac e late
    exact ⟨true,P,Q,R,pr,ep,eq,er,ma,fun _ h => bq (.inl h),br,
      fun h => by contradiction,cr⟩
  · have early : (a,c) ∈ l := by simpa [e,ne.symm,late] using ac
    obtain ⟨u,v,h⟩ := List.append_of_mem early
    rw [h,List.append_assoc,List.cons_append] at e
    obtain ⟨P,Q,R,pr,ep,eq,er,ma,cq,cr,br⟩ := split_source lac lab e (by simp)
    refine ⟨false,P,Q,R,?_,?_,eq,er,ma,fun h => by contradiction,br,fun _ => cq,cr⟩
    · intro i hi pi
      rcases pr i hi pi with ⟨p,x,z,y⟩ | k
      · exact .inl ⟨p,x,y,z⟩
      · exact .inr k
    · intro i hi ext
      obtain ⟨x,z,y⟩ := ep i hi ext
      exact ⟨x,y,z⟩

/-- If c already reaches b, no exclusion for the late b-cone is needed.
    In that case the entire cone can be treated as late. -/
private theorem middle_split (base : Loose es L b c) (bc : (b,c) ∈ es) :
    ∃ U V : Pred,
      (∀ i ∈ L, Parents es b i →
        (U i ∧ path i b es ∧ path i c es) ∨ (V i ∧ path i b es)) ∧
      (∀ i ∈ L, Ext L es U i → path i b es ∧ path i c es) ∧
      (∀ i ∈ L, Ext L es V i → path i b es) ∧
      NoSend L es b U ∧ NoSend L es b V ∧
      (¬path c b es → NoSend L es c V) := by
  by_cases h : path c b es
  · refine ⟨fun _ => False,Area es L b (fun _ => True),?_,?_,?_,?_,
      area_nosend_loose base _,fun hn => (hn h).elim⟩
    · exact fun _ hi e => .inr ⟨area_parents hi trivial e,pathOfEdge e⟩
    · rintro i hi ⟨_,j,_,f,_⟩
      exact f.elim
    · intro i hi ext
      obtain ⟨l,s,p,eq,_,_,ip⟩ := area_ext_loose base hi ext
      rw [eq]
      exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
    · exact fun _ _ f => f.elim
  · obtain ⟨l,s,eq⟩ := List.append_of_mem bc
    obtain ⟨U,V,k⟩ :=
      Tri.split_at (T := fun i => path i b es ∧ path i c es) base h eq (by
        intro i _ ip
        rw [eq]
        exact ⟨join_path ip (pathRefl _ _),join_path ip (pathOfEdge List.mem_cons_self)⟩)
    exact ⟨U,V,k.early,k.extP,k.extQ,k.missP,k.missQ,fun _ => k.missB⟩

private theorem supplied {S T : Pred} {i j : Nat} (hi : i ∈ L) (hj : j ∈ L)
    (e : (i,j) ∈ es) (ext : ∀ i ∈ L, Ext L es S i → T i) (sj : S j) :
    S i ∨ T i := by
  by_cases h : S i
  · exact .inl h
  · exact .inr (ext i hi ⟨h,j,hj,sj,e⟩)

private theorem reaches_later (f : Bool) (i b c : Nat) (es : History) :
    ((if f then reaches i c es else reaches i b es) = true) ↔
      path i (if f then c else b) es := by
  cases f <;> simp [reaches_spec]

/-- A transitive triple admits the same certificate in the full history,
    even when additional exceptional vertices lie outside the triple. -/
theorem build_outside {es : History} {L R D : List Nat} {a b c t : Nat}
    (w : Setup es L R t) (p : (D++[a,b,c]).Perm R)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    ∃ m S, Certificate es L a b c m S := by
  classical
  obtain ⟨lab,lac,lbc,lcb⟩ := loose_triple w p
  obtain ⟨f,P,Q,R₀,k⟩ := first_split lab lac ab ac (w.hi _ bc).2.2
  obtain ⟨U,V,pr,eu,ev,mu,mv,cv⟩ := middle_split lbc bc
  let W := Area es L c (fun _ => True)
  have ew (i : Nat) (hi : i ∈ L) (ext : Ext L es W i) : path i c es := by
    obtain ⟨l,s,p,eq,_,_,ip⟩ := area_ext_loose lcb hi ext
    rw [eq]
    exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
  let m : Mode := ⟨f,reaches b a es,reaches c a es,reaches c b es⟩
  let S : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R₀ i),decide (U i),decide (V i),decide (W i)⟩
  refine ⟨m,S,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro i hi e
    simpa only [pa,S,m,known,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      reaches_later,reaches_spec,and_assoc,or_assoc] using k.parent i hi e
  · intro i hi e
    simpa only [pb,S,known,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      reaches_spec,and_assoc] using pr i hi e
  · intro i hi e
    have h : W i := area_parents hi trivial e
    simpa only [pc,S,known,Bool.and_eq_true,decide_eq_true_eq,reaches_spec] using
      And.intro h (pathOfEdge (show (i,c) ∈ es from e))
  · intro i hi j hj e
    simp only [le,more,m,S,known,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,reaches_later,reaches_spec,and_assoc]
    exact ⟨supplied hi hj e k.ep,supplied hi hj e k.eq,supplied hi hj e k.er,
      supplied hi hj e eu,supplied hi hj e ev,supplied hi hj e ew⟩
  · intro i hi h
    apply k.ma i hi
    simpa [missA,S,or_assoc] using h
  · intro i hi h
    simp only [missB,m,S,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,← Bool.not_eq_true,reaches_spec] at h
    rcases h with (u | v) | ⟨nb,r | ⟨hfirst,q⟩⟩
    · exact mu i hi u
    · exact mv i hi v
    · exact k.br nb i hi r
    · exact k.bq hfirst nb i hi q
  · intro i hi h
    simp only [missC,m,S,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,← Bool.not_eq_true,reaches_spec] at h
    rcases h with ((z | ⟨nc,v⟩) | ⟨nc,r⟩) | ⟨⟨nf,q⟩,nc⟩
    · exact area_nosend_loose lcb _ i hi z
    · exact cv nc i hi v
    · exact k.cr nc i hi r
    · exact k.cq ((Bool.not_eq_true f).mp nf) (Decidable.not_and_iff_or_not.mp nc) i hi q

theorem build {es : History} {L : List Nat} {a b c t : Nat}
    (w : Setup es L [a,b,c] t)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    ∃ m S, Certificate es L a b c m S :=
  build_outside (D := []) w (List.Perm.refl _) ab bc ac

end RA.Tour

