import RestrictedAddition.CriticalBlock

namespace RA
open Grouped

/-- On a path between two vertices of B, the next vertex reaches the
source by continuing to the target and then returning to the source. -/
private theorem critical_path {n m : Nat} {es : History} {D B : List Nat}
    (b : CriticalBlock n m es D B) {x y : Nat} (hx : x ∈ B) (hy : y ∈ B)
    (p : Back es y x) : Back (Pair.induced es B) y x := by
  induction p with
  | here => exact .here
  | @prev x z e tail ih =>
    have hz : z ∈ B := b.maximal x hx z
      ⟨.prev e .here, (b.same x hx y hy).2.trans tail⟩
    exact .prev (List.mem_filter.mpr ⟨e,decide_eq_true ⟨hx,hz⟩⟩) (ih hz)

/-- A maximal strongly connected component remains strongly connected
after restricting the history to edges with both endpoints in it. -/
theorem critical_strong {n m : Nat} {es : History} {D B : List Nat}
    (b : CriticalBlock n m es D B) :
    ∀ x ∈ B, ∀ y ∈ B, SameComponent (Pair.induced es B) x y := by
  intro x hx y hy
  obtain ⟨xy,yx⟩ := b.same x hx y hy
  exact ⟨critical_path b hx hy xy,critical_path b hy hx yx⟩

end RA
