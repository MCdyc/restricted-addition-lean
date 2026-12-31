import RestrictedAddition.FiveDefs

namespace RA.Gate
open Pair Grouped

/-- A direct event or a final contact supplies the link at its own cut. -/
theorem AtTime.link {es l : History} {L : List Nat} {a b : Nat}
    (h : AtTime es L a b l) (base : Loose es L a b) (rev : (b,a) ∉ es) :
    Link es L a b l := by
  obtain ⟨x,s,eq,rfl | ⟨_,xl,zone,_,last⟩⟩ := h
  · apply contact_link base rev eq (.inl rfl)
    intro z hz area bz
    have az : a ≠ z := fun e => (List.nodup_cons.mp base.nd).1
      (List.mem_cons_of_mem _ (e.symm ▸ hz))
    apply area_nosend_loose base _ z hz area
    apply base.hc a z hz az
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a z ((a,x)::s) from .inr ⟨rfl,pathOfEdge bz⟩)
  · exact contact_link base rev eq (.inr ⟨xl,zone⟩) last

theorem AtTime.distinct {es l k : History} {L : List Nat} {a b c d : Nat}
    (h : AtTime es L a b l) (j : AtTime es L c d k) (ne : a ≠ c) :
    l.length ≠ k.length := by
  obtain ⟨x,s,eq,_⟩ := h
  obtain ⟨y,t,eq',_⟩ := j
  intro len
  have rest := List.append_inj_right (eq.symm.trans eq') len
  exact ne (congrArg Prod.fst (List.cons.inj rest).1)

/-- A longer prefix contains the direct event at the earlier cut. -/
theorem AtTime.prior {es l k : History} {L : List Nat} {a b : Nat}
    (h : AtTime es L a b l) (pre : List.IsPrefix k es) (lt : l.length < k.length)
    (edge : (a,b) ∈ es) : (a,b) ∈ k := by
  obtain ⟨x,s,eq,hx⟩ := h
  have xb := hx.resolve_right (fun soft => soft.1 edge)
  subst x
  rw [List.prefix_iff_eq_take.mp pre,eq,List.take_append]
  apply List.mem_append.mpr
  right
  rw [show k.length-l.length = (k.length-l.length-1)+1 by omega,List.take_succ_cons]
  exact List.mem_cons_self

end RA.Gate
