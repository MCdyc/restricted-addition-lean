import RestrictedAddition.DropRegions

namespace RA.Drop
open Pair Gate Grouped

variable {es l k r s : History} {L : List Nat} {a b c d : Nat}

/-- C → D precedes A → C. A contact with a cone rooted after the latter
cut would carry C to a cone which the real transfer forbids it to enter. -/
theorem after_ac (ac : Loose es L a c) (ad : Loose es L a d)
    (eq : es = k ++ (a,c)::r) (cd : (c,d) ∈ es)
    (ca : ¬path c a es) (da : ¬path d a es) (an : ¬path a d es) : Miss es L a d k := by
  have ban := (Tail.actual_cut ac eq ca).ban
  have before : (c,d) ∈ k := by
    rw [eq] at cd
    apply (List.mem_append.mp cd).resolve_right
    intro after
    have ne : a ≠ c := ac.hi (a,c) (by rw [eq]; simp)
    have later := (List.mem_cons.mp after).resolve_left (by simp [ne.symm])
    apply an
    rw [eq]
    exact join_path (pathRefl _ k)
      (show path a d ((a,c)::r) from .inr ⟨rfl,pathOfEdge later⟩)
  intro i hi area di
  obtain ⟨u,v,p,e,_,np,x,hx,ax,dx⟩ := area_cross_loose ad da hi area di
  have fl : fresh (k ++ (a,c)::r) := eq ▸ ac.hf
  have pa : (p,a) ∈ k ++ (a,c)::r := by rw [← eq,e]; simp
  have late := later_suffix fl (eq.symm.trans e) ((List.mem_append.mp pa).resolve_left np) dx
  have away : c ∉ L := (List.nodup_cons.mp (List.nodup_cons.mp ac.nd).2).1
  apply ban x hx ax
  apply ac.hc c x hx (fun e => away (e.symm ▸ hx))
  rw [eq]
  exact join_path (pathOfEdge before) (pathOfEdge late)

private theorem cover (es : History) (L : List Nat) (a : Nat) (l k : History) :
    ∀ i ∈ L, Zone es L a i →
      Tail.Start es L a l k i ∨ Tail.Between es L a l k i ∨ Late es L a k i := by
  intro i _ zone
  rcases Tail.cover zone k with p | r
  · exact (Tail.earlier p l).imp_right Or.inl
  · exact .inr (.inr r)

/-- Split A at its two transfers. With the middle contact excluded,
D can only contact the first cone, in either order of the transfers. -/
theorem first (ab : Loose es L a b) (ac : Loose es L a c) (ad : Loose es L a d)
    (ch : Spire.Shape es a b c d) (ba : ¬path b a es) (ca : ¬path c a es)
    (da : ¬path d a es) (an : ¬path a d es) (ban : ¬Hit es L a b c d) :
    ∃ f P Q R, Outer.Trio es L a b c f P Q R ∧ NoSend L es d (fun i => Q i ∨ R i) ∧
      (∀ i ∈ L, Zone es L a i → P i ∨ Q i ∨ R i) := by
  obtain ⟨l,s,e⟩ := List.append_of_mem ch.ab
  obtain ⟨k,r,j⟩ := List.append_of_mem ch.ac
  have bb := Tail.actual_cut ab e ba
  have cc := Tail.actual_cut ac j ca
  have block := after_ac ac ad j ch.cd ca da an
  rcases List.prefix_or_prefix_of_prefix bb.pre cc.pre with lk | kl
  · have mb : Miss es L a b k := fun i hi area =>
      bb.ban i hi (area_mono (I:=fun p => (p,a) ∉ k) (fun _ h m => h (lk.subset m)) area)
    have q := Tail.truncate ab bb cc mb
    have mid : NoSend L es d (Tail.Between es L a l k) :=
      Classical.byContradiction (fun hit => ban ⟨l,s,k,r,e,j,lk.subset,hit⟩)
    exact ⟨true,_,_,_,⟨q.pa,q.ep,q.eq,q.er,q.ma,q.mb,q.mc⟩,
      fun i hi z => z.elim (mid i hi) (block i hi),cover es L a l k⟩
  · have mc : Miss es L a c l := fun i hi area =>
      cc.ban i hi (area_mono (I:=fun p => (p,a) ∉ l) (fun _ h m => h (kl.subset m)) area)
    have q := Tail.truncate ac cc bb mc
    refine ⟨false,_,_,_,⟨?_,?_,q.eq,q.er,q.ma,?_,?_⟩,?_,cover es L a k l⟩
    · intro i hi edge
      rcases q.pa i hi edge with ⟨p,x,y,z⟩|other
      · exact .inl ⟨p,x,z,y⟩
      · exact .inr other
    · intro i hi ext
      obtain ⟨x,y,z⟩ := q.ep i hi ext
      exact ⟨x,z,y⟩
    · simpa using q.mc
    · simpa using q.mb
    · rintro i hi (m|n)
      · exact block i hi (area_mono (I:=fun p => (p,a) ∉ k ∧ (p,a) ∈ l) (fun _ h => h.1) m)
      · exact block i hi (area_mono (I:=fun p => (p,a) ∉ l) (fun _ h t => h (kl.subset t)) n)

end RA.Drop
