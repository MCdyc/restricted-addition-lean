import RestrictedAddition.CompleteThree
import RestrictedAddition.Flex

namespace RA.Grouped

variable {es : History} {L R : List Nat} {a b c t : Nat} {M : Marks}

/-- The three vertices can be chosen from an arbitrary exceptional list. -/
theorem mark_transitive (w : Setup es L R t) (m : Allocation es L R t M)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    deg es a + deg es b + deg es c + 6 ≤
      3 * R.length + takeCount L M a + takeCount L M b + takeCount L M c := by
  obtain ⟨D,p⟩ := Tri.three_last ha hb hc (w.hi _ ab).2.2 (w.hi _ ac).2.2 (w.hi _ bc).2.2
  obtain ⟨d,S,h⟩ := Tour.build_outside w p ab bc ac
  have cnt := Tour.tour_outside w p h (Tour.all_safe d) ab bc ac
  have pay := Nat.le_trans (Tour.tour_credit p w h (Tour.all_enough d)) (local_cover w m p)
  have len := p.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at pay
  omega

/-- A row of maximum score cannot participate in a transitive triangle. -/
theorem top_avoids {u : Nat} (w : Setup es L R t) (m : Allocation es L R t M)
    (e : Extreme es L R M u) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    u ∉ [a,b,c] := by
  have := mark_transitive w m ha hb hc ab bc ac
  have d := (w.hi _ ab).2.2
  have f := (w.hi _ ac).2.2
  have g := (w.hi _ bc).2.2
  have top := e.top
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl | rfl | rfl)
  · have := e.rest b hb d.symm
    have := e.rest c hc f.symm
    omega
  · have := e.rest a ha d
    have := e.rest c hc g.symm
    omega
  · have := e.rest a ha f
    have := e.rest b hb g
    omega

end RA.Grouped

namespace RA
open Grouped

/-- Constraints on the history at equality in the allocation bound. -/
structure SharpRows (es : History) (R : List Nat) : Prop extends Rigid es R where
  peak : ∃ u ∈ R, (∀ x, Exposed es R x → x = u) ∧
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, (a,b) ∈ es → (b,c) ∈ es → (a,c) ∈ es → u ∉ [a,b,c]

theorem sharp_rows {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) (f : Forced es L R t) : SharpRows es R := by
  obtain ⟨M,m⟩ := allocate w
  obtain ⟨u,e⟩ := f M m
  exact ⟨rigid_of_extreme w m e, u, e.mem, e.source,
    fun _ x _ y _ z => top_avoids w m e x y z⟩

end RA
