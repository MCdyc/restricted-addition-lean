import RestrictedAddition.QuadLoss

namespace RA
open Grouped Pair

variable {V R L : List Nat} {n m h : Nat} {es : History}

namespace Quad

/-- Either the indirect-label estimates suffice, or there are four
    exceptional rows with no indirect pair among them and either at
    least five actual transfers or a compatible order of the six cuts. -/
def Solved (n : Nat) (V : List Nat) (es : History) : Prop :=
  Enough es (exceptions n es) ∨
    (indirect es (exceptions n es) = 0 ∧ (exceptions n es).length = 4 ∧
      ¬Hard es V (exceptions n es))

theorem overflow_solved (nd : V.Nodup) (sub : V ⊆ List.range n)
    (hi : inside V es) (hf : fresh es) (pos : 0 < h) (ok : Solved n V es) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  rcases ok with enough | ⟨zero,four,easy⟩
  · exact overflow_cuts nd sub hi hf pos (.enough enough)
  · obtain ⟨L,p,hc⟩ := split_exceptions nd sub hi
    exact Nat.le_of_not_lt fun bad =>
      easy (hard_of_loss nd hi hf pos p hc (clear_zero zero) four bad)

private theorem of_rows (hi : inside (List.range n) es) (hr : RowBound n m es)
    (pay : es.length ≤ unitBound (List.range n).length m + rowOverflow (List.range n) es m) :
    es.length ≤ unitBound n m := by
  have each : (List.range n).map (fun i => width (List.range n) es i - m) =
      (List.range n).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi'
    exact Nat.sub_eq_zero_of_le
      ((width_spec List.nodup_range hi hi').mpr (hr i (List.mem_range.mp hi')))
  simpa [rowOverflow,each,List.map_const',List.sum_replicate_nat] using pay

end Quad

/-- A direct test on the whole history with four designated rows. -/
theorem uniform_quad_five (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (p : (R++L).Perm (List.range n)) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (four : R.length = 4) (five : 5 ≤ (induced es R).length) :
    es.length ≤ unitBound n m :=
  Quad.of_rows hi hr (Quad.overflow_five List.nodup_range hi hf hm p hc cl four five)

/-- In the same setting a compatible order works with any number
    of missing pairs. -/
theorem uniform_quad_transitive (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (cl : Gate.Clear es R) (ord : Quad.Transitive es L R) :
    es.length ≤ unitBound n m :=
  Quad.of_rows hi hr (Quad.overflow_transitive List.nodup_range hi hf hm p hc cl ord)

/-- The five-transfer test specialized to the actual exceptional rows. -/
theorem uniform_quad_five_exceptions (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (zero : indirect es (exceptions n es) = 0) (four : (exceptions n es).length = 4)
    (five : 5 ≤ (induced es (exceptions n es)).length) : es.length ≤ unitBound n m := by
  obtain ⟨_,p,hc⟩ := split_exceptions List.nodup_range (List.Subset.refl _) hi
  exact uniform_quad_five hm hi hf hr p hc (Quad.clear_zero zero) four five

/-- Test each critical component of the original graph on its own
    exceptional rows. -/
theorem uniform_quad_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (test : ∀ D B, CriticalBlock n m es D B → Quad.Solved n B (induced es B)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,h,b,c,_,loss⟩ := four_core_of_violation hm hi hf hr bad
  exact Nat.not_le_of_lt loss (Quad.overflow_solved c.nd c.sub c.hi c.hf
    (Nat.lt_of_lt_of_le (by decide) c.large) (test D B b))

/-- Components may instead be chosen in the graph of one-way transfers.
    The local tests still see every original operation in the component. -/
theorem uniform_quad_forward (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (test : ∀ D B, CriticalBlock n m (forwardOnly es) D B → Quad.Solved n B (induced es B)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,b,loss⟩ := forward_critical (k:=0) hm hi hf hr bad
  have short := b.short
  exact Nat.not_le_of_lt loss (Quad.overflow_solved (List.nodup_append.mp b.nd).2.1
    (fun _ i => b.sub (List.mem_append_right D i)) (Quad.inside_induced hi B)
    (hf.sublist List.filter_sublist) (by omega) (test D B b))

theorem weighted_quad_forward {K : Nat} {a : State} (hm : PrefixSize n K a m)
    (hpos : 0 < m) (hs : monoOn n a) (hl : Legal (List.range n) K a es)
    (test : ∀ D B, CriticalBlock (n+(m-1)) m (forwardOnly (expanded n m K a es)) D B →
      Quad.Solved (n+(m-1)) B (induced (expanded n m K a es) B)) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_quad_forward hpos hi hf (expanded_rows hm hpos hs hl) test
  have := expanded_cost hm hpos hs es
  omega

end RA
