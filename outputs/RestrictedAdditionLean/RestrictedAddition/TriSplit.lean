import RestrictedAddition.TriDefs

namespace RA.Tri
open RA.Pair

/-- Cut the ordinary inputs at the transfer a → b. An ordinary label
already at a before the transfer satisfies the given carry condition.
The later cone cannot receive from b, since it would also receive a. -/
theorem split_at {es l s : History} {L : List Nat} {a b : Nat} {T : Pred}
    (base : Loose es L a b) (hn : ¬path b a es) (eq : es = l ++ (a,b)::s)
    (carry : ∀ i ∈ L, path i a l → T i) :
    ∃ P Q : Pred, Split es L a b P Q T := by
  let P := Area es L a (Parents l a)
  let Q := Area es L a (Parents s a)
  have fl : fresh (l ++ (a,b)::s) := eq ▸ base.hf
  have ab : a ≠ b := base.hi (a,b) (by rw [eq]; simp)
  have miss : NoSend L es a Q := area_nosend_loose base _
  refine ⟨P,Q,?_,?_,?_,area_nosend_loose base _,miss,?_⟩
  · intro i hi edge
    have cases : (i,a) ∈ l ∨ (i,a) ∈ s := by
      simpa [Parents,eq,ab] using edge
    rcases cases with early | late
    · exact .inl ⟨area_parents hi early edge,carry i hi (pathOfEdge early)⟩
    · exact .inr ⟨area_parents hi late edge,pathOfEdge edge⟩
  · intro i hi ext
    obtain ⟨u,v,p,e,_,early,ip⟩ := area_ext_loose base hi ext
    have sub := earlier_prefix fl (eq.symm.trans e) early
    have pa : path i a (u ++ [(p,a)]) :=
      join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
    exact carry i hi (pathMono sub pa)
  · intro i hi ext
    obtain ⟨u,v,p,e,_,_,ip⟩ := area_ext_loose base hi ext
    unfold Knows
    rw [e]
    exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
  · intro i hi hq send
    obtain ⟨u,v,p,e,_,hp,z,hz,area,bz⟩ := area_cross_loose base hn hi hq send
    have late : (p,a) ∈ (a,b)::s := List.mem_cons_of_mem _ hp
    have sub := later_suffix fl (eq.symm.trans e) late
    have after : (b,z) ∈ s :=
      (List.mem_cons.mp (sub bz)).resolve_left (by simp [ab.symm])
    have ne : a ≠ z := fun h =>
      (List.nodup_cons.mp base.nd).1 (List.mem_cons_of_mem _ (h.symm ▸ hz))
    apply miss z hz area
    apply base.hc a z hz ne
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge after⟩)

end RA.Tri
