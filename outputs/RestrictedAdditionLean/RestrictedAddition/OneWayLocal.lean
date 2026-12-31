import RestrictedAddition.OneWayCut

namespace RA

/-- If B is an inclusion-minimal violation measured using ambient
reachability, its internal edges with no return path in the original
history meet every proper cut in the outgoing direction. -/
theorem one_way_local {es : History} {B X : List Nat} {h : Nat}
    (nd : B.Nodup) (hf : fresh es) (loop : ∀ e ∈ es, e.1 ≠ e.2) (pos : 0 < h)
    (bad : unitBound B.length h + rowOverflow B es h < (Pair.induced es B).length)
    (minimal : ∀ (V : List Nat) (k : Nat), V ⊆ B → V.length < B.length → V.Nodup → 0 < k →
      (Pair.induced es V).length ≤ unitBound V.length k + rowOverflow V es k)
    (sub : X ⊆ B) (ne : X ≠ []) (proper : ∃ y ∈ B, y ∉ X) :
    ∃ x ∈ X, ∃ y ∈ B, y ∉ X ∧ (x,y) ∈ es ∧ ¬path y x es := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt bad
  apply OneWay.partition_bound nd hf loop pos minimal sub ne proper
  intro x hx y hy yx e
  exact Classical.byContradiction fun n => no ⟨x,hx,y,hy,yx,e,n⟩

end RA
