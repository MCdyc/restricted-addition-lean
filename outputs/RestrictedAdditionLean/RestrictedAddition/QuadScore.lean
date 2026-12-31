import RestrictedAddition.QuadDense

namespace RA.Quad
open Pair Grouped Gate

variable {es : History} {T B : List Nat} {t : Nat}

theorem Scored.sum (s : Scored es T B t) :
    (B.map (deg es)).sum ≤ (T.map (room es B t)).sum + 6 := by
  obtain ⟨a,b,c,d,p,z⟩ := s
  have e : room es [a,b,c,d] t = room es B t := by
    funext i
    unfold room sends
    rw [p.length_eq,(p.filter _).length_eq]
  rw [e] at z
  rw [← (p.map (deg es)).sum_nat]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem pay_four_or_more (w : Setup es T B t) (cl : Gate.Clear es B)
    (four : B.length = 4) (more : 4 ≤ (Pair.induced es B).length) :
    (B.map (deg es)).sum ≤ (T.map (room es B t)).sum + 6 := by
  apply Scored.sum
  by_cases five : 5 ≤ (induced es B).length
  · obtain ⟨a,b,c,d,pm,o⟩ := five_order w cl four five
    have ct := clear_perm pm cl
    have wt := Gate.setup_perm w pm
    refine ⟨a,b,c,d,pm,?_⟩
    rcases o with ord | ch | ch | ch
    · exact Frame.via_routes (f:=⟨es,T,a,b,c,d⟩) wt ord ct
    · exact Inner.score wt ct ch
    · exact Outer.score wt ct ch
    · exact Side.score wt ct ch
  have c : ClearFour (B++T) es B T := ⟨w.nd,w.hi,w.hf,.refl _,w.hc,cl,by omega⟩
  exact four_pays c four (by omega) w cl (fun _ _ _ _ => Iff.rfl)

end RA.Quad
