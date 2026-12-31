import RestrictedAddition.GateCarry

namespace RA.Gate
open Pair Grouped

variable {es ab ac bc : History} {L : List Nat} {a b c : Nat} {I F : Pred}

/-- Both the chosen parents and the external senders of their cones
    carry the asserted information. -/
theorem control (lab : Loose es L a b) (h : Cargo es L a I F) :
    Control es L a I F := by
  constructor
  · intro i hi e sel
    obtain ⟨u,v,eq⟩ := List.append_of_mem (show (i,a) ∈ es from e)
    exact ⟨area_parents hi sel e,pathOfEdge e,h i hi sel u v eq i hi (pathRefl _ _)⟩
  · intro i hi ext
    obtain ⟨u,v,p,eq,hp,sel,ip⟩ := area_ext_loose lab hi ext
    refine ⟨?_,h p hp sel u v eq i hi (pathOfEdge ip)⟩
    unfold Knows
    rw [eq]
    exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)

/-- A label reaching an ordinary member of a cone must itself lie
    in the cone or on its external boundary. -/
theorem enter {x i : Nat} (hc : CleanRows es L)
    (hx : x ∈ L) (inside : Area es L a I x) (pathx : path i x es) :
    Area es L a I i ∨ Ext L es (Area es L a I) i := by
  by_cases h : Area es L a I i
  · exact .inl h
  have ne : i ≠ x := fun e => h (e.symm ▸ inside)
  exact .inr ⟨h,x,hx,inside,hc i x hx ne pathx⟩

theorem crosses {i : Nat} (lab : Loose es L a b)
    (hi : i ∈ L) (ext : Ext L es (Area es L a I) i) : path i a es := by
  obtain ⟨u,v,p,eq,_,_,ip⟩ := area_ext_loose lab hi ext
  rw [eq]
  exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)

theorem toC (lac : Loose es L a c) (lca : Loose es L c a) (e : Link es L a c ac) :
    Cargo es L a (Parents ac a) (ToC es L c) := by
  rcases e.pass with direct | ⟨x,hx,z,send⟩
  · intro p hp sel u v eq i hi ip
    exact .inl (direct p hp sel u v eq i hi ip)
  · intro p hp sel u v eq i hi ip
    rcases enter lac.hc hx z (send p hp sel u v eq i hi ip) with mem | ext
    · exact .inr mem
    · exact .inl (crosses lca hi ext)

/-- Use one common cone witness for the whole family, so that the
    choice of the early or late alternative is independent of i. -/
theorem toB (lab : Loose es L a b) (lbc : Loose es L b c) (lcb : Loose es L c b)
    (e : Link es L a b ab) (k : Link es L b c bc) :
    ∃ early : Bool, Cargo es L a (Parents ab a) (ToB es L b c bc early) := by
  rcases e.pass with direct | ⟨x,hx,z,send⟩
  · refine ⟨false,?_⟩
    intro p hp sel u v eq i hi ip
    exact Or.inl (direct p hp sel u v eq i hi ip)
  by_cases early : Early es L b bc x
  · refine ⟨true,?_⟩
    intro p hp sel u v eq i hi ip
    rcases enter lab.hc hx early (send p hp sel u v eq i hi ip) with mem | ext
    · exact Or.inl mem
    · exact Or.inr ((control lbc (toC lbc lcb k)).2 i hi ext)
  · have late : Late es L b bc x := by
      obtain ⟨l,r,p,eq,hp,_,back⟩ := z
      exact ⟨l,r,p,eq,hp,fun e => early ⟨l,r,p,eq,hp,e,back⟩,back⟩
    refine ⟨false,?_⟩
    intro p hp sel u v eq i hi ip
    rcases enter lab.hc hx late (send p hp sel u v eq i hi ip) with mem | ext
    · exact Or.inr mem
    · exact Or.inl (crosses lbc hi ext)

end RA.Gate

