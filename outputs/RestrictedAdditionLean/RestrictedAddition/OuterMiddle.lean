import RestrictedAddition.OuterRegions
import RestrictedAddition.QuadTransitive

namespace RA.Outer
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat}

theorem two_out (ab : Loose es L a b) (ac : Loose es L a c)
    (eb : (a,b) ∈ es) (ec : (a,c) ∈ es) (ne : b ≠ c)
    (nb : ¬path b a es) (nc : ¬path c a es) :
    ∃ f P Q R, Trio es L a b c f P Q R := by
  obtain ⟨l,s,e⟩ := List.append_of_mem eb
  by_cases late : (a,c) ∈ s
  · obtain ⟨P,Q,R,pr,ep,eq,er,ma,bq,br,cr⟩ := Tour.split_source ab ac e late
    refine ⟨true,P,Q,R,pr,ep,eq,er,ma,?_,?_⟩
    · intro i hi h
      exact h.elim (fun z => bq (.inl nb) i hi z.2) (br nb i hi)
    · intro i hi h
      exact cr nc i hi (h.resolve_left (fun z => Bool.noConfusion z.1))
  · have early : (a,c) ∈ l := by simpa [e,ne.symm,late] using ec
    obtain ⟨u,v,h⟩ := List.append_of_mem early
    rw [h,List.append_assoc,List.cons_append] at e
    obtain ⟨P,Q,R,pr,ep,eq,er,ma,cq,cr,br⟩ := Tour.split_source ac ab e (by simp)
    refine ⟨false,P,Q,R,?_,?_,eq,er,ma,?_,?_⟩
    · intro i hi pi
      rcases pr i hi pi with ⟨p,x,z,y⟩ | k
      · exact .inl ⟨p,x,y,z⟩
      · exact .inr k
    · intro i hi ext
      obtain ⟨x,z,y⟩ := ep i hi ext
      exact ⟨x,y,z⟩
    · intro i hi k
      exact br nb i hi (k.resolve_left (fun z => Bool.noConfusion z.1))
    · intro i hi k
      exact k.elim (fun z => cq (.inl nc) i hi z.2) (cr nc i hi)

theorem one_out (base : Loose es L c d) (edge : (c,d) ∈ es) (no : ¬path d c es) :
    ∃ V W, Duo es L c d V W := by
  obtain ⟨l,s,eq⟩ := List.append_of_mem edge
  obtain ⟨U,V,k⟩ :=
    Tri.split_at (T := fun i => path i c es ∧ path i d es) base no eq (by
      intro i _ ip
      rw [eq]
      exact ⟨join_path ip (pathRefl _ _),join_path ip (pathOfEdge List.mem_cons_self)⟩)
  exact ⟨U,V,k.early,k.extP,k.extQ,fun i hi e => e.elim (k.missP i hi) (k.missQ i hi),k.missB⟩

theorem no_back {R : List Nat} (w : Setup es L R t) (cl : Clear es R)
    (ha : a ∈ R) (hb : b ∈ R) (edge : (a,b) ∈ es) : ¬path b a es := by
  have ne : a ≠ b := (w.hi _ edge).2.2
  exact fun p => fresh_asymm w.hf ne edge (cl _ hb _ ha ne.symm p)

theorem loose {R : List Nat} (w : Setup es L R t)
    (hx : a ∈ R) (hy : b ∈ R) (ne : a ≠ b) : Loose es L a b := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp w.nd
  have nx : a ∉ L := fun h => sep a hx a h rfl
  have ny : b ∉ L := fun h => sep b hy b h rfl
  exact ⟨fun _ h => (w.hi _ h).2.2,w.hf,by simp [ne,nx,ny,nd],w.ho,w.hc⟩

theorem order_caps (w : Setup es L [a,b,c,d] t) (h : Chain es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 3 ∧ sends es [a,b,c,d] d ≤ 2 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.bc,rev h.bd,rev h.cd,h.ad,h.da,
    h.ab,h.ac,h.bc,h.bd,h.cd]

end RA.Outer
