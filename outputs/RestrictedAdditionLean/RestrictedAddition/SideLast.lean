import RestrictedAddition.SideRegions

namespace RA.Side
open Pair Gate Grouped

/-- A forced d → b contact must land in S. Ordinary labels previously
received by d either belong to S or reach both b and c. -/
theorem last {es : History} {L : List Nat} {b c d : Nat} {S T : Pred}
    (bd : Loose es L b d) (missing : (b,d) ∉ es) (back : (d,b) ∉ es)
    (blocked : ¬path b d es) (bb : Duo es L b c S T) (no : NoSend L es d T)
    (all : ∀ i ∈ L, Zone es L b i → S i ∨ T i) (rev : ¬Points es L b d) :
    ∃ X Y, Last es L b c d S X Y := by
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = b ∧ Zone es L d e.2) ∨ (e.1 = d ∧ Zone es L b e.2))
  rcases last_match contact es with none | ⟨l,s,⟨v,x⟩,cut,⟨hx,h⟩,final⟩
  · apply False.elim ∘ rev
    exact empty_cut back (.inl fun i hi z di => none _ di ⟨hi,.inr ⟨rfl,z⟩⟩)
  change v = b ∧ Zone es L d x ∨ v = d ∧ Zone es L b x at h
  rcases h with ⟨rfl,zd⟩ | ⟨vd,zb⟩
  · exact (rev (at_contact bd back cut (.inr ⟨hx,zd⟩)
      fun i hi z di => final _ di ⟨hi,.inr ⟨rfl,z⟩⟩)).elim
  subst v
  have db : Loose es L d b :=
    ⟨bd.hi,bd.hf,(List.Perm.swap d b L).nodup bd.nd,bd.ho,bd.hc⟩
  have dx : (d,x) ∈ es := by rw [cut]; simp
  have sx : S x := (all x hx zb).resolve_right (fun late => no x hx late dx)
  have link := contact_link db missing cut (.inr ⟨hx,zb⟩)
    (fun i hi z bi => final _ bi ⟨hi,.inl ⟨rfl,z⟩⟩)
  have cargo : Cargo es L d (Parents l d) (Arrive es b c S) := by
    intro p hp sel u r eq i hi ip
    have reach := cut_cargo bd.hf cut p hp sel u r eq i hi ip
    by_cases inside : S i
    · exact .inl inside
    have ix : i ≠ x := fun e => inside (e.symm ▸ sx)
    exact .inr (bb.ev i hi ⟨inside,x,hx,sx,bd.hc i x hx ix reach⟩)
  have info := Gate.control db cargo
  refine ⟨Gate.Early es L d l,Late es L d l,?_,info.2,?_,?_,link.late blocked⟩
  · intro i hi edge
    by_cases early : (i,d) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · exact fun _ hi ext => crosses db hi ext
  · rintro i hi (h | h) <;> exact area_nosend_loose db _ i hi h

end RA.Side
