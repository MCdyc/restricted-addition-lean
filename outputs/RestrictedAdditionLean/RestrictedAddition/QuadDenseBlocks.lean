import RestrictedAddition.QuadDense

namespace RA
open Grouped Pair

variable {V R L : List Nat} {n m h : Nat} {es : History}

namespace Quad

/-- Local tests use original edges restricted to a component, including
the edges suppressed temporarily in forwardOnly. -/
def DenseSolved (n : Nat) (V : List Nat) (es : History) : Prop :=
  Solved n V es ∨
    (indirect es (exceptions n es) = 0 ∧ (exceptions n es).length ≤ 4 ∧
     4 ≤ (induced es (exceptions n es)).length)

theorem overflow_dense_solved (nd : V.Nodup) (sub : V ⊆ List.range n)
    (hi : inside V es) (hf : fresh es) (pos : 0 < h) (ok : DenseSolved n V es) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  rcases ok with old | ⟨zero,four,dense⟩
  · exact overflow_solved nd sub hi hf pos old
  · obtain ⟨L,p,hc⟩ := split_exceptions nd sub hi
    exact overflow_dense ⟨nd,hi,hf,p,hc,clear_zero zero,four⟩ pos dense

end Quad

/-- Test each critical component of the original graph on its own
    exceptional rows. -/
theorem uniform_quad_dense_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (test : ∀ D B, CriticalBlock n m es D B → Quad.DenseSolved n B (induced es B)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,h,b,c,_,loss⟩ := four_core_of_violation hm hi hf hr bad
  exact Nat.not_le_of_lt loss (Quad.overflow_dense_solved c.nd c.sub c.hi c.hf
    (Nat.lt_of_lt_of_le (by decide) c.large) (test D B b))

/-- Components may instead be chosen in the graph of one-way transfers.
    The local tests still see every original operation in the component. -/
theorem uniform_quad_dense_forward (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (test : ∀ D B, CriticalBlock n m (forwardOnly es) D B → Quad.DenseSolved n B (induced es B)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,b,loss⟩ := forward_critical (k:=0) hm hi hf hr bad
  have short := b.short
  exact Nat.not_le_of_lt loss (Quad.overflow_dense_solved (List.nodup_append.mp b.nd).2.1
    (fun _ i => b.sub (List.mem_append_right D i)) (Quad.inside_induced hi B)
    (hf.sublist List.filter_sublist) (by omega) (test D B b))

theorem weighted_quad_dense_forward {K : Nat} {a : State} (hm : PrefixSize n K a m)
    (hpos : 0 < m) (hs : monoOn n a) (hl : Legal (List.range n) K a es)
    (test : ∀ D B, CriticalBlock (n+(m-1)) m (forwardOnly (expanded n m K a es)) D B →
      Quad.DenseSolved (n+(m-1)) B (induced (expanded n m K a es) B)) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_quad_dense_forward hpos hi hf (expanded_rows hm hpos hs hl) test
  have := expanded_cost hm hpos hs es
  omega

end RA
