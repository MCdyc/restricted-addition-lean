import RestrictedAddition.GateStrict

namespace RA.Gate
open Pair

theorem arrow_perm {es : History} {L T : List Nat} {a b : Nat} (perm : T.Perm L)
    (h : Arrow es L a b) : Arrow es T a b := by
  have area (v : Nat) (I : Pred) : Area es T v I = Area es L v I := by
    let restrict (V : List Nat) (s : History) :=
      s.filter fun e => decide (e.1 ∈ V ∧ e.2 ∈ V)
    have eq (s : History) : restrict T s = restrict L s := by
      simp only [restrict, perm.mem_iff]
    funext i
    change (∃ l s p, es = l ++ (p,v)::s ∧ p ∈ T ∧ I p ∧ Back (restrict T s) p i) =
      (∃ l s p, es = l ++ (p,v)::s ∧ p ∈ L ∧ I p ∧ Back (restrict L s) p i)
    simp only [eq, perm.mem_iff]
  obtain ⟨l,link,early,pass⟩ := h
  refine ⟨l,⟨link.pre,link.rev,?_,?_⟩,?_,?_⟩
  · simpa only [Miss, NoSend, area, perm.mem_iff] using link.late
  · simpa only [Cargo, Zone, area, perm.mem_iff] using link.pass
  · simpa only [area, perm.mem_iff] using early
  · simpa only [Zone, area, perm.mem_iff] using pass

end RA.Gate
