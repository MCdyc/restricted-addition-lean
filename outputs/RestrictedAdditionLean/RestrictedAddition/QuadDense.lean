import RestrictedAddition.QuadMatching
import RestrictedAddition.SpireBound

namespace RA
open Pair Grouped

variable {V R L : List Nat} {es : History} {n h m : Nat}

namespace Quad

/-- The shape is determined before padding. The score holds with arbitrary
ordinary rows and any timing compatible with the four actual transfers. -/
theorem four_pays (w : ClearFour V es R L) (four : R.length = 4)
    (cnt : (induced es R).length = 4) : Pays es R := by
  rcases tip_or_pays w four cnt with ⟨a,b,c,d,p,sh⟩ | ok
  · exact Pays.perm p (Spire.pays sh)
  · exact ok

theorem sparse_of_loss (w : ClearFour V es R L) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    (induced es R).length ≤ 3 := by
  have four := (w.size pos bad).1
  have hard := (hard_of_loss w.nd w.hi w.hf pos w.p w.hc w.cl four bad).1
  apply Nat.le_of_not_lt
  intro many
  exact Nat.not_le_of_lt bad (Pays.overflow w.nd w.hi w.hf pos w.p w.hc w.cl
    (four_pays w four (by omega)))

/-- The overflow inequality for at most four designated rows, at least
four internal transfers and no hidden label between designated rows. -/
theorem overflow_dense (w : ClearFour V es R L) (pos : 0 < h)
    (many : 4 ≤ (induced es R).length) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  have := sparse_of_loss w pos bad
  omega

/-- Restrict the residual zero-hidden-pair question to induced cores
with at least three unused pairs. -/
def RemainingSparse : Prop :=
  ∀ n V g R L k, ZeroCore n V g R L k → (induced g R).length ≤ 3 →
    g.length ≤ unitBound V.length k + rowOverflow V g k

theorem zero_iff_sparse : ZeroStatement ↔ RemainingSparse := by
  rw [zero_iff_remaining]
  constructor
  · exact fun z n V g R L k c _ => z n V g R L k c
  · intro z n V g R L k c
    apply Nat.le_of_not_lt
    intro bad
    have pos : 0 < k := by have := c.large; omega
    exact Nat.not_le_of_lt bad (z n V g R L k c (sparse_of_loss c.toClearFour pos bad))

end Quad

theorem uniform_quad_dense (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (p : (R++L).Perm (List.range n)) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (four : R.length ≤ 4) (dense : 4 ≤ (induced es R).length) :
    es.length ≤ unitBound n m :=
  Quad.use_rows hi hr (Quad.overflow_dense ⟨List.nodup_range,hi,hf,p,hc,cl,four⟩ hm dense)

theorem uniform_quad_dense_exceptions (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (zero : indirect es (exceptions n es) = 0) (four : (exceptions n es).length ≤ 4)
    (dense : 4 ≤ (induced es (exceptions n es)).length) : es.length ≤ unitBound n m := by
  obtain ⟨_,p,hc⟩ := split_exceptions List.nodup_range (List.Subset.refl _) hi
  exact uniform_quad_dense hm hi hf hr p hc (Quad.clear_zero zero) four dense

end RA
