import RestrictedAddition.QuadLoss
import RestrictedAddition.QuadDrop
import RestrictedAddition.QuadRemove
import RestrictedAddition.QuadLarge
import RestrictedAddition.QuadAlgebra

namespace RA.Quad
open Pair Grouped Gate

variable {V L R : List Nat} {es : History} {h : Nat}

private theorem add_each (V : List Nat) (a : Nat) (f g : Nat → Nat)
    (le : ∀ i ∈ V, f i ≤ a + g i) :
    (V.map f).sum ≤ V.length*a + (V.map g).sum := by
  induction V with
  | nil => simp
  | cons i V ih =>
    have := le i List.mem_cons_self
    have := ih (fun _ x => le _ (List.mem_cons_of_mem _ x))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Averaging over deletions preserves the difference between the
number of vertices and the threshold. No restriction on hidden pairs. -/
theorem deletion (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (p : (R++L).Perm V) (hc : CleanRows es L) (large : 4 ≤ h) (far : h+3 ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (mini : ∀ x ∈ V, (induced es (V.erase x)).length ≤ unitBound (V.erase x).length (h-1) +
      rowOverflow (V.erase x) (induced es (V.erase x)) (h-1)) :
    (V.length-2) * (es.length - (unitBound V.length h + rowOverflow V es h))
      ≤ (V.length-h) * R.length := by
  apply average large far (large_rows nd hi hf p hc far) bad
  rw [← drop_edges nd hi]
  refine Nat.le_trans (add_each V (unitBound (V.length-1) (h-1)) _ _ ?_)
    (Nat.add_le_add_left (drop_cost nd (by omega) far) _)
  intro x hx
  simpa only [List.length_erase_of_mem hx] using mini x hx

theorem ClearFour.small (w : ClearFour V es R L) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (mini : ∀ x ∈ V, (induced es (V.erase x)).length ≤ unitBound (V.erase x).length (h-1) +
      rowOverflow (V.erase x) (induced es (V.erase x)) (h-1)) :
    V.length ≤ 4*(V.length-h)+2 := by
  obtain ⟨four,large,far⟩ := w.size pos bad
  have q := deletion w.nd w.hi w.hf w.p w.hc large far bad mini
  rw [four] at q
  have bound := Nat.mul_le_mul_left (V.length-2)
    (show 1 ≤ es.length - (unitBound V.length h + rowOverflow V es h) by omega)
  omega

end RA.Quad
