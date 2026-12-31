import RestrictedAddition.OuterRegions

namespace RA.Outer
open Pair Gate Grouped

/-- If the missing outer pair cannot point forward, its last contact
comes from d and enters the early region P of a. It splits the inputs
of d into those covered through P and those protected from a. -/
theorem last {es : History} {L : List Nat} {a b c d : Nat} {f : Bool} {P Q R : Pred}
    (ad : Loose es L a d) (ch : Chain es a b c d) (cl : Clear es [a,b,c,d])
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

end RA.Outer
