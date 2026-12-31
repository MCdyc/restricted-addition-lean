import RestrictedAddition.GateResidue

namespace RA.Gate
open Grouped

/-- A and B have no direct edge and their contact precedes B to C. -/
def EarlyMissing : Prop :=
  ∀ es L a b c t ab bc ca, Residue es L a b c t ab bc ca →
    (a,b) ∉ es → ab.length < bc.length →
    es.length ≤ unitBound (3+L.length) (t+1)

/-- All the other orders of the three contacts. -/
def OtherOrders : Prop :=
  ∀ es L a b c t ab bc ca, Residue es L a b c t ab bc ca →
    ((a,b) ∈ es ∨ bc.length ≤ ab.length) →
    es.length ≤ unitBound (3+L.length) (t+1)

theorem three_iff_orders : ThreeBound ↔ EarlyMissing ∧ OtherOrders := by
  constructor
  · intro h
    constructor
    · intro es L a b c t ab bc ca r _ _
      exact h es L [a,b,c] t r.setup r.large rfl
    · intro es L a b c t ab bc ca r _
      exact h es L [a,b,c] t r.setup r.large rfl
  · rintro ⟨early,other⟩ es L R t w sm three
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨a,b,c,ab,bc,ca,_,r⟩ := residue_of_violation w sm three bad
    apply Nat.not_le_of_lt bad
    by_cases edge : (a,b) ∈ es
    · exact other es L a b c t ab bc ca r (.inl edge)
    rcases Nat.lt_or_ge ab.length bc.length with before | later
    · exact early es L a b c t ab bc ca r edge before
    · exact other es L a b c t ab bc ca r (.inr later)

end RA.Gate

namespace RA
open Gate Grouped
variable {n m : Nat} {es : History}

/-- Arbitrarily many exceptional rows globally, at most three per
critical component. The two remaining hypotheses are explicit. -/
theorem uniform_three_of_orders (early : EarlyMissing) (other : OtherOrders)
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (few : ∀ D B, CriticalBlock n m es D B → (exceptions n (Pair.induced es B)).length ≤ 3) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  have big : 3 < m := Nat.lt_of_not_ge fun sm =>
    Nat.not_le_of_lt bad (small_rows_three hm sm hi hf hr)
  obtain ⟨D,B,b,loss,c⟩ := critical_loss_at (k:=0) hm hi hf hr bad
  have three := Nat.le_antisymm (few D B b) c.many
  have sub : B ⊆ List.range n := fun _ hb => b.sub (List.mem_append.mpr (.inr hb))
  obtain ⟨L,p,hc⟩ := split_block hi (List.nodup_append.mp b.nd).2.1 sub
  obtain ⟨fs,fi,ff,fr,pm,fc,_,cost⟩ := attach_block hi hf hr b p hc
  obtain ⟨T,w,_,_,sz⟩ := local_setup hm fi ff fr b.nd pm fc
  have bound := three_iff_orders.mpr ⟨early,other⟩ fs T _ _ w (by omega) three
  rw [degree_sum_on b.nd fi] at cost
  rw [Nat.sub_add_cancel hm,← three,← sz] at bound
  exact Nat.not_le_of_lt loss (Nat.le_trans cost bound)

theorem weighted_three_of_orders {K : Nat} {a : State}
    (early : EarlyMissing) (other : OtherOrders)
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es)
    (few : ∀ D B, CriticalBlock (n+(m-1)) m (expanded n m K a es) D B →
      (exceptions (n+(m-1)) (Pair.induced (expanded n m K a es) B)).length ≤ 3) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_three_of_orders early other hpos hi hf (expanded_rows hm hpos hs hl) few
  have := expanded_cost hm hpos hs es
  omega

end RA
