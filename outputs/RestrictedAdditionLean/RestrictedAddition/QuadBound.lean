import RestrictedAddition.InnerBound
import RestrictedAddition.SideBound
import RestrictedAddition.QuadFive

namespace RA.Quad
open Pair Grouped Gate

variable {es : History} {V L R : List Nat} {h t : Nat}

/-- At most one missing pair, with an arbitrary number of ordinary rows. -/
theorem five_bound (w : Setup es L R t) (small : R.length ≤ t+1)
    (cl : Clear es R) (four : R.length = 4) (five : 5 ≤ (induced es R).length) :
    ((R++L).map (deg es)).sum ≤ unitBound (R.length+L.length) (t+1) := by
  obtain ⟨a,b,c,d,pm,o⟩ := five_order w cl four five
  have ct := clear_perm pm cl
  have wt := Gate.setup_perm w pm
  have len : [a,b,c,d].length = 4 := rfl
  have pay := room_finish wt (by rw [pm.length_eq]; exact small)
  have cost : deg es a + deg es b + deg es c + deg es d ≤
    (L.map (room es [a,b,c,d] t)).sum + 6 := by
    rcases o with ord | ch | ch | ch
    · exact Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) wt ord ct
    · exact Inner.score wt ct ch
    · exact Outer.score wt ct ch
    · exact Side.score wt ct ch
  rw [len,show unitBound 4 4 = 6 from rfl] at pay
  rw [← ((pm.append_right L).map (deg es)).sum_nat,← pm.length_eq,len,
    List.map_append,List.sum_append]
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

theorem overflow_five (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (four : R.length = 4) (five : 5 ≤ (induced es R).length) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  obtain ⟨_,T,t,w,small,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  have clear : Clear (es++tail) R := by
    intro x hx y hy ne xy
    have xv := p.subset (List.mem_append_left L hx)
    exact List.mem_append.mpr (.inl (cl x hx y hy ne (Gate.restrict_path hi ft xv xy)))
  have inc : (induced es R).Sublist (induced (es++tail) R) :=
    List.Sublist.filter _ (List.sublist_append_left es tail)
  have := five_bound w small clear four (Nat.le_trans five inc.length_le)
  omega

end RA.Quad
