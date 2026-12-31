import RestrictedAddition.GroupOrder
import RestrictedAddition.Components

namespace RA.Grouped

/-- A direct transfer to v or a transfer to its ordinary predecessor cone. -/
def Interacts (es : History) (L : List Nat) (x v : Nat) : Prop :=
  (x,v) ∈ es ∨ ∃ i ∈ L, (x,i) ∈ es ∧ Pair.Area es L v (fun _ => True) i

private theorem back_mono {es fs : History} {x p : Nat}
    (sub : fs.Sublist es) (h : Back fs p x) : Back es p x := by
  induction h with
  | here => exact .here
  | prev e _ ih => exact .prev (sub.subset e) ih

/-- Restoring discarded edges preserves the cut at a chosen transfer and
    embeds its old suffix into the new suffix. -/
private theorem lift_area {es fs : History} {L : List Nat} {v i : Nat} {I : Pair.Pred}
    (sub : fs.Sublist es) (h : Pair.Area fs L v I i) : Pair.Area es L v I i := by
  obtain ⟨l,s,p,eq,hp,hI,hb⟩ := h
  rw [eq] at sub
  have tail := (List.sublist_append_right l ((p,v)::s)).trans sub
  obtain ⟨r,u,er,mem,hs⟩ := List.cons_sublist_iff.mp tail
  obtain ⟨a,b,ab⟩ := List.append_of_mem mem
  rw [ab,List.append_assoc,List.cons_append] at er
  have hsub : s.Sublist (b ++ u) := hs.trans (List.sublist_append_right _ _)
  change Back (Pair.induced s L) p i at hb
  have ht : (Pair.induced s L).Sublist (Pair.induced (b ++ u) L) := hsub.filter _
  exact ⟨a,b ++ u,p,er,hp,hI,back_mono ht hb⟩

theorem zone_of_send {es : History} {L B : List Nat} {x i : Nat}
    (hz : i ∈ B ∨ (i ∈ L ∧ zone es L B i)) (he : (x,i) ∈ es) :
    ∃ v ∈ B, Interacts es L x v := by
  rcases hz with hi | ⟨hi,v,hv,area⟩
  · exact ⟨i,hi,.inl he⟩
  · exact ⟨v,hv,.inr ⟨i,hi,he,lift_area List.filter_sublist area⟩⟩

/-- Every interaction gives static directed reachability, even if its
    edges are not traversed in chronological order. -/
theorem interacts_back {es : History} {L : List Nat} {x v : Nat}
    (h : Interacts es L x v) : Back es v x := by
  rcases h with e | ⟨i,_,e,l,s,p,eq,_,_,hb⟩
  · exact .prev e .here
  · have pv : (p,v) ∈ es := by rw [eq]; simp
    have sub : (Pair.induced s L).Sublist es := by
      rw [eq]
      exact List.filter_sublist.trans
        ((List.sublist_cons_self (p,v) s).trans (List.sublist_append_right l _))
    change Back (Pair.induced s L) p i at hb
    have vi := (Back.prev pv Back.here).trans (back_mono sub hb)
    exact .prev e vi

end RA.Grouped

