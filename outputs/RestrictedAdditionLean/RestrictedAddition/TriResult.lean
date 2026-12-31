import RestrictedAddition.AllocationBound
import RestrictedAddition.TriVia
import RestrictedAddition.TriCount
import RestrictedAddition.TriOutside
import RestrictedAddition.TriCharge

namespace RA.Tri
open Grouped

variable {es : History} {L R : List Nat} {a b c t : Nat} {M : Marks}

theorem three_last (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ D, (D++[a,b,c]).Perm R := by
  have h := (List.mem_erase_of_ne ab.symm).mpr hb
  have k := (List.mem_erase_of_ne bc.symm).mpr ((List.mem_erase_of_ne ac.symm).mpr hc)
  exact ⟨_,List.perm_append_comm.trans
    ((((List.perm_cons_erase k).symm.cons b).trans (List.perm_cons_erase h).symm).cons a
      |>.trans (List.perm_cons_erase ha).symm)⟩

theorem no_flow (w : Setup es L R t) (m : Allocation es L R t M)
    {u : Nat} (ex : Extreme es L R M u)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (tr : Flow es a b c) : False := by
  obtain ⟨ab,pac⟩ := tr.edges
  have nac := tr.2.2.1
  have ne : a ≠ b := (w.hi _ ab).2.2
  have ac := tr.1
  have bc := tr.2.1
  have eq := ex.source a ⟨ha,c,hc,ac,pac,nac⟩
  subst u
  have ba : ¬path b a es := fun h => ne (ex.source b
    ⟨hb,a,ha,ne.symm,h,fresh_asymm w.hf ne ab⟩).symm
  have ebc : (b,c) ∈ es := by
    apply Classical.byContradiction
    intro h
    apply ne
    apply Eq.symm
    apply ex.source b
    refine ⟨hb,c,hc,bc,?_,h⟩
    obtain ⟨_,_,_,l,s,e,p⟩ := tr
    rw [e]
    exact pathMono ((List.sublist_cons_self _ s).trans (List.sublist_append_right _ _)) p
  have cb : ¬path c b es := fun h => ac (ex.source c
    ⟨hc,b,hb,bc.symm,h,fresh_asymm w.hf bc ebc⟩).symm
  obtain ⟨D,pm⟩ := three_last ha hb hc ne ac bc
  obtain ⟨P,Q,U,V,W,cut⟩ := flow_cut w pm tr ebc ba cb
  obtain ⟨da,db,dc,sa,sb,sc,ka,kb,kc,d⟩ := outside_budget w pm ab ebc pac nac
  have one := tri_offset cut sa sb sc ka kb kc
  have two := tri_credit w pm cut
  have pay := Nat.le_trans two (local_cover w m pm)
  have size := pm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at size
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at pay
  have first := ex.top
  have second := ex.rest b hb ne.symm
  have third := ex.rest c hc ac.symm
  omega

theorem no_via (w : Setup es L R t) (m : Allocation es L R t M)
    {u : Nat} (ex : Extreme es L R M u)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (tr : Via es a b c) : False := by
  obtain ⟨ab,bc,_⟩ := tr.edges
  have ac : a ≠ c := fun e => fresh_asymm w.hf (w.hi _ ab).2.2 ab
    (show (b,a) ∈ es by rwa [e])
  obtain ⟨nac,l,s,eq,p⟩ := tr
  exact no_flow w m ex ha hb hc ⟨ac,(w.hi _ bc).2.2,nac,l,s,eq,pathOfEdge p⟩

end RA.Tri
