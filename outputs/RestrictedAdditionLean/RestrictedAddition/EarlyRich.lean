import RestrictedAddition.EarlyNum

namespace RA.Early
open Gate Pair Grouped

/-- Strictly more direct parents than low marks force a first high point.
Its parent budget is tight, so the indirect labels are all earlier and
outside the zone. -/
theorem rich {es ab bc ca : History} {L : List Nat} {a b c t v : Nat}
    (d : Data es L a b c t ab bc ca) (s : Score es L a b c t)
    (k : Basic es L a b c t) (hv : v ∈ [a,b,c])
    (small : num L (M es L t v) + num L (D es v) ≤ t-2)
    (more : num L (M es L t v) < num L (Parents es v)) :
    ∃ q, Rich es L t v q := by
  have existsHigh : ∃ i ∈ L, H es L t v i := by
    apply Classical.byContradiction
    intro none
    apply Nat.not_le_of_lt more
    apply nle
    intro i hi par
    have z : Zone es L v i := area_parents hi trivial par
    exact ⟨Nat.le_of_not_lt (fun h => none ⟨i,hi,z,h⟩), k.avoid v hv i hi z⟩
  obtain ⟨i,hi,hit⟩ := existsHigh
  obtain ⟨q,hq,hqH,first⟩ := earliest (P := H es L t v) hi hit
  have lower := k.high2 q hq hqH.2 v hv (k.avoid v hv q hq hqH.1)
  have sub : ∀ j ∈ L, Parents es q j → J es L t v j := by
    intro j hj par
    rcases k.fromJ v hv q hq hqH.1 j hj par with high | low
    · exact (Nat.not_le_of_lt (k.order j hj q hq par) (first j hj high)).elim
    · exact low
  have bound : num L (J es L t v) ≤ num L (M es L t v) + num L (D es v) :=
    nunion L (M es L t v) (D es v)
  have pcount := k.cnt q hq
  have incl := nle sub
  have allJ (j : Nat) (hj : j ∈ L) (h : J es L t v j) : (j,q) ∈ es := by
    apply Classical.byContradiction
    intro no
    have strict := nlt sub hj h no
    omega
  have before (j : Nat) (hj : j ∈ L) (h : J es L t v j) : rank L j < rank L q :=
    k.order j hj q hq (allJ j hj h)
  -- Equality also forces both remaining distinguished points to send.
  have full := s.full q hq hqH.2
  have twoSends : sends es [a,b,c] q = 2 := by
    have := d.r.large
    omega
  have two : ordinary es L q = t - 2 := by rw [← full, twoSends]; omega
  refine ⟨q, ⟨hq,hqH,first⟩, Nat.le_trans bound small, by omega, before,
    fun j hj h => allJ j hj (.inr h), ?_, two⟩
  intro j hj dj zj
  have prior := before j hj (.inr dj)
  have mj : M es L t v j :=
    ⟨Nat.le_of_not_lt (fun h => Nat.not_le_of_lt prior (first j hj ⟨zj,h⟩)),
      k.avoid v hv j hj zj⟩
  have strict : num L (J es L t v) < num L (M es L t v) + num L (D es v) :=
    nover (P := M es L t v) (Q := D es v) hj mj dj
  omega

end RA.Early
