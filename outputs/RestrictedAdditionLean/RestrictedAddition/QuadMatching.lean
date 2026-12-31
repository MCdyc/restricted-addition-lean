import RestrictedAddition.QuadShapes
import RestrictedAddition.BasinBound

namespace RA
open Pair Gate Grouped

variable {es : History} {V R L : List Nat} {n m h : Nat}

namespace Quad

/-- The one directed graph not handled by the other eight shape lemmas. -/
def Tip (es : History) (R : List Nat) : Prop :=
  ∃ a b c d, [a,b,c,d].Perm R ∧ Spire.Shape es a b c d

theorem tip_or_pays (w : ClearFour V es R L) (four : R.length = 4)
    (cnt : (induced es R).length = 4) : Tip es R ∨ Pays es R := by
  obtain ⟨a,b,c,d,p,sh⟩ := four_shapes w four cnt
  cases sh with
  | flat o => exact .inr (Pays.perm p (Flat.pays o))
  | diamond o => exact .inr (Pays.perm p (Diamond.pays o))
  | cross o => exact .inr (Pays.perm p (Cross.pays o))
  | fan o => exact .inr (Pays.perm p (Fan.pays o))
  | reflex o => exact .inr (Pays.perm p (Reflex.pays o))
  | tail o => exact .inr (Pays.perm p (Tail.pays o))
  | apex o => exact .inr (Pays.perm p (Apex.pays o))
  | basin o => exact .inr (Pays.perm p (Basin.pays o))
  | spire o => exact .inl ⟨a,b,c,d,p,o⟩

theorem overflow_except_tip (w : ClearFour V es R L) (pos : 0 < h)
    (many : 4 ≤ (induced es R).length) (except : ¬Tip es R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  have four := (w.size pos bad).1
  have hard := hard_of_loss w.nd w.hi w.hf pos w.p w.hc w.cl four bad
  have pay : Pays es R := (tip_or_pays w four (Nat.le_antisymm hard.1 many)).resolve_left except
  exact Nat.not_le_of_lt bad (Pays.overflow w.nd w.hi w.hf pos w.p w.hc w.cl pay)

theorem overflow_matching (w : ClearFour V es R L) (pos : 0 < h)
    (mat : Matching es R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  have four := (w.size pos bad).1
  apply Nat.not_le_of_lt bad
  apply overflow_except_tip w pos (mat.four w four)
  rintro ⟨a,b,c,d,p,sh⟩
  have nd := p.symm.nodup (List.nodup_append.mp (w.p.symm.nodup w.nd)).1
  simp at nd
  have eq := mat d (p.subset (by simp)) a (p.subset (by simp)) b (p.subset (by simp))
    (Ne.symm nd.1.2.2) (Ne.symm nd.2.1.2) sh.da sh.ad sh.db sh.bd
  exact nd.1.1 eq

theorem use_rows (hi : inside (List.range n) es) (hr : RowBound n m es)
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

theorem uniform_quad_matching (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (p : (R++L).Perm (List.range n)) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (four : R.length ≤ 4) (mat : Quad.Matching es R) :
    es.length ≤ unitBound n m :=
  Quad.use_rows hi hr (Quad.overflow_matching ⟨List.nodup_range,hi,hf,p,hc,cl,four⟩ hm mat)

end RA
