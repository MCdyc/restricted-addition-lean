import RestrictedAddition.WheelDefs

namespace RA.Wheel
open Pair Grouped Gate

variable {es l : History} {L : List Nat} {a b c t : Nat} {I F : Pred}

/-- A regular label entering an ordinary cone is in that cone or on its boundary. -/
private theorem at_cone {x i : Nat} (hc : CleanRows es L)
    (hx : x ∈ L) (ax : Area es L a I x) (ix : path i x es) :
    Area es L a I i ∨ Ext L es (Area es L a I) i := by
  by_cases e : Area es L a I i
  · exact .inl e
  have ne : i ≠ x := fun h => e (h.symm ▸ ax)
  exact .inr ⟨e,x,hx,ax,hc i x hx ne ix⟩

private theorem self_ext (base : Loose es L a b) :
    ∀ i ∈ L, Ext L es (Area es L a I) i → path i a es := by
  have h : Cargo es L a I (fun _ => True) := fun _ _ _ _ _ _ _ _ _ => trivial
  exact fun i hi e => ((control base h).2 i hi e).1

private theorem split_zone {x : Nat} (e : Zone es L a x) :
    Early es L a l x ∨ Late es L a l x := by
  obtain ⟨u,v,p,eq,hp,_,back⟩ := e
  by_cases h : (p,a) ∈ l
  · exact .inl ⟨u,v,p,eq,hp,h,back⟩
  · exact .inr ⟨u,v,p,eq,hp,h,back⟩

private theorem split_parent (ctrl : Control es L a I F) (i : Nat)
    (hi : i ∈ L) (e : Parents es a i) :
    (Area es L a I i ∧ path i a es ∧ F i) ∨
      (Area es L a (fun p => ¬I p) i ∧ path i a es) := by
  by_cases h : I i
  · exact .inl (ctrl.1 i hi e h)
  · exact .inr ⟨area_parents hi h e,pathOfEdge e⟩

/-- The second cut is by whether c contacts the individual cone. This
    puts the pivot's destination cone on the side inaccessible to c,
    even if its root sent to b before b's chosen cut. -/
theorem build (w : Setup es L [a,b,c] t) (h : Pivot es L a b c)
    (cl : Clear es [a,b,c]) (_nca : (c,a) ∉ es) :
    ∃ P Q U V W R, Wheel es L a b c P Q U V W R := by
  obtain ⟨lab,lac,lbc,lcb⟩ := Tour.loose_triple (a:=a) (b:=b) (c:=c) (D:=[]) w (List.Perm.refl _)
  obtain ⟨ab,e,missC,sendA⟩ := h.witness
  obtain ⟨bc,f⟩ := h.bc
  obtain ⟨ca,g,sendC⟩ := h.ca
  have ab_ne : a ≠ b := fun he => (List.nodup_cons.mp lab.nd).1 (List.mem_cons.mpr (.inl he))
  have bc_ne : b ≠ c := fun he => (List.nodup_cons.mp lbc.nd).1 (List.mem_cons.mpr (.inl he))
  have ac_ne : a ≠ c := fun he => (List.nodup_cons.mp lac.nd).1 (List.mem_cons.mpr (.inl he))
  have missB := e.late fun p => e.rev (cl _ (by simp) _ (by simp) ab_ne.symm p)
  have missCb := f.late fun p => f.rev (cl _ (by simp) _ (by simp) bc_ne.symm p)
  have missA := g.late fun p => g.rev (cl _ (by simp) _ (by simp) ac_ne p)
  let P := Early es L a ab
  let Q := Late es L a ab
  let J : Pred := fun p => NoSend L es c (Root es L b p)
  let I : Pred := fun p => ¬ J p
  let U := Area es L b I
  let V := Area es L b J
  let W := Early es L c ca
  let R := Late es L c ca
  have cp : Control es L a (Parents ab a) (fun i => path i b es ∨ V i) := by
    apply control lab
    rcases sendA with direct | ⟨p,safe,x,hx,root,carry⟩
    · intro q hq sel u v eq i hi ip
      exact .inl (direct q hq sel u v eq i hi ip)
    · have vx : V x := area_mono (fun y hy => by subst y; exact safe) root
      intro q hq sel u v eq i hi ip
      rcases at_cone w.hc hx vx (carry q hq sel u v eq i hi ip) with inside | ext
      · exact .inr inside
      · exact .inl (self_ext lbc i hi ext)
  have cu : Control es L b I (fun i => path i c es ∨ W i ∨ R i) := by
    apply control lbc
    intro p hp sel u v eq i hi ip
    have early : Parents bc b p := by
      apply Classical.byContradiction
      intro late
      apply sel
      intro x hx root
      exact missCb x hx (area_mono (fun y hy => by subst y; exact late) root)
    rcases toC lbc lcb f p hp early u v eq i hi ip with reach | zone
    · exact .inl reach
    · exact .inr (split_zone zone)
  have cw : Control es L c (Parents ca c)
      (fun i => P i ∨ (path i a es ∧ (path i b es ∨ V i))) := by
    apply control lcb
    intro p hp sel u v eq i hi ip
    rcases sendC with none | ⟨x,hx,zone,cx,carry⟩
    · exact (none p hp sel).elim
    have px : P x := (split_zone (l:=ab) zone).resolve_right (fun q => missC x hx q cx)
    exact (at_cone w.hc hx px (carry p hp sel u v eq i hi ip)).imp_right (cp.2 i hi)
  refine ⟨P,Q,U,V,W,R,split_parent cp,?_,split_parent cw,
    cp.2,self_ext lab,cu.2,self_ext lbc,cw.2,self_ext lcb,?_,?_,?_⟩
  · intro i hi edge
    by_cases j : J i
    · exact .inr ⟨area_parents hi j edge,pathOfEdge edge⟩
    · exact .inl (cu.1 i hi edge j)
  · intro i hi h
    rcases h with e | e | e
    · exact area_nosend_loose lab _ i hi e
    · exact area_nosend_loose lab _ i hi e
    · exact missA i hi e
  · intro i hi h
    rcases h with e | e | e
    · exact missB i hi e
    · exact area_nosend_loose lbc _ i hi e
    · exact area_nosend_loose lbc _ i hi e
  · intro i hi h
    rcases h with e | ⟨u,v,p,eq,hp,j,back⟩ | e | e
    · exact missC i hi e
    · exact j i hi ⟨u,v,p,eq,hp,rfl,back⟩
    · exact area_nosend_loose lcb _ i hi e
    · exact area_nosend_loose lcb _ i hi e

end RA.Wheel
