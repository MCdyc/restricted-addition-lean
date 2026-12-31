import RestrictedAddition.SpireShape
import RestrictedAddition.ApexChain

namespace RA.Spire
open Gate Pair Grouped

variable {es l : History} {L : List Nat} {u d v : Nat} {P F G : Pred}

/-- A forced transfer into one of the early input cones of u selects
a cut at d. All labels received before this cut must be accounted for
by the early region P or by its boundary. -/
theorem backward (du : Loose es L d u) (dn : ¬path d u es) (un : ¬path u d es)
    (rev : ¬Points es L u d)
    (all : ∀ x ∈ L, Zone es L u x → (d,x) ∈ es → P x)
    (ext : ∀ i ∈ L, Ext L es P i → G i) :
    ∃ l, Tail.Two es L d u (fun i => P i ∨ G i) (Gate.Early es L d l) (Late es L d l) := by
  obtain ⟨l,s,x,cut,hx,z,miss⟩ := Apex.forced_contact du (fun e => dn (pathOfEdge e))
    (fun e => un (pathOfEdge e)) un rev
  have px := all x hx z (by rw [cut]; simp)
  have sl : Tail.Slice es L d u l (fun i => P i ∨ G i) :=
    ⟨⟨_,cut.symm⟩,miss,Tail.aim du hx px ext (cut_cargo du.hf cut)⟩
  exact ⟨l,sl.two du⟩

/-- The remaining forward cut may be virtual. Its landing cone at D
is chosen once for all labels of all ordinary parents before the cut. -/
theorem forward (vd : Loose es L v d) (dn : ¬path d v es) (yes : Points es L v d)
    (dd : Tail.Two es L d u F (Gate.Early es L d l) (Late es L d l)) :
    ∃ (z : Bool) (k : History), Tail.Slice es L v d k (fun i =>
      if z then Gate.Early es L d l i ∨ (path i d es ∧ F i)
      else Late es L d l i ∨ path i d es) := by
  obtain ⟨k,link⟩ := yes
  rcases link.pass with direct | ⟨x,hx,zone,pass⟩
  · refine ⟨false,k,link.pre,link.late dn,?_⟩
    intro p hp sel v r eq i hi ip
    exact Or.inr (direct p hp sel v r eq i hi ip)
  rcases Tail.cover zone l with x1 | x2
  · exact ⟨true,k,link.pre,link.late dn,Tail.aim vd hx x1 dd.ep pass⟩
  · exact ⟨false,k,link.pre,link.late dn,Tail.aim vd hx x2 dd.eq pass⟩

end RA.Spire
