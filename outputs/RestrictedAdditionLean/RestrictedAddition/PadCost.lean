import RestrictedAddition.LocalMinimum
import RestrictedAddition.LocalDelete

namespace RA.Realize.Critical
open Grouped

variable {L R : List Nat} {es : History} {t δ : Nat}

theorem nonempty (c : Critical es L R t δ) : L ≠ [] := by
  intro emp
  subst L
  have d := degree_sum_on c.setup.nd c.setup.hi
  have m := pair_bound c.setup.nd c.setup.hi c.setup.hf
  have eq := c.eq
  have pos := c.pos
  simp only [List.append_nil,List.map_nil,List.sum_nil] at d m eq
  omega

/-- If the threshold exceeds the number of distinguished vertices,
the first ordinary vertex has positive padding. Its necessary target
has many ordinary predecessors. -/
theorem threshold_le (c : Critical es L R t δ) : t+1 ≤ (R++L).length := by
  have ne := c.nonempty
  cases L with
  | nil => contradiction
  | cons i L =>
    rw [List.length_append,List.length_cons]
    by_cases small : t ≤ R.length
    · omega
    have w := c.setup
    have ord (j) (hj : j ∈ i::L) : ordinary es (i::L) j ≤ (i::L).idxOf j :=
      order_predecessors (List.nodup_append.mp w.nd).2.1 w.ho w.hf hj
        (fun h => (w.hi _ h).2.2 rfl)
    have o := ord i List.mem_cons_self
    simp only [List.idxOf_cons_self] at o
    have q := degree_parts w i
    have padPos : 0 < pad es R t i := by
      unfold pad room
      have : sends es R i ≤ R.length := List.length_filter_le _ _
      omega
    obtain ⟨j,hj,_,big⟩ := pad_target w c.miniL c.eq c.pos List.mem_cons_self padPos
    have jpred := ord j hj
    have jlim := List.idxOf_lt_length_of_mem hj
    rw [List.length_cons] at jlim
    omega

private theorem balance {D : List Nat} (sz : D.length + R.length = t+1)
    (large : t+1 ≤ (R++L).length) :
    unitBound (R++L).length (t+1) + unitBound D.length D.length =
      unitBound R.length R.length + L.length*t := by
  have a := unitBound_identity large
  have b := unitBound_identity (m:=t+1) (n:=(D++(R++L)).length)
    (by rw [List.length_append]; omega)
  rw [padded_balance (L:=L) sz,List.length_append,Nat.add_mul] at b
  simp only [Nat.add_sub_cancel] at a b
  cases D with
  | nil => simp only [List.length_nil,Nat.zero_mul,Nat.mul_zero,
      show unitBound 0 0 = 0 from rfl] at b ⊢; omega
  | cons i D =>
    rw [List.length_cons] at sz b ⊢
    have eq : (D.length+1)*t = (D.length+1)*D.length + R.length*(D.length+1) := by
      rw [show t = D.length + R.length by omega,Nat.mul_add,Nat.mul_comm _ R.length]
    have d := unitBound_identity (Nat.le_refl (D.length+1))
    rw [Nat.add_sub_cancel] at d
    omega

/-- The original length deficit and the total padding are related exactly. -/
theorem pad_balance (c : Critical es L R t δ) :
    es.length + (L.map (pad es R t)).sum =
      unitBound (R++L).length (t+1) + unitBound (t+1-R.length) (t+1-R.length) + δ := by
  have h := balance (D:=List.range (t+1-R.length))
    (by rw [List.length_range]; exact Nat.sub_add_cancel c.small) c.threshold_le
  rw [List.length_range] at h
  have eq := c.eq
  have cost := sum_pad c.setup
  have len := degree_sum_on c.setup.nd c.setup.hi
  rw [List.map_append,List.sum_append] at len
  omega

theorem pad_cost (c : Critical es L R t δ) (ok : es.length ≤ unitBound (R++L).length (t+1)) :
    unitBound (t+1-R.length) (t+1-R.length) + δ ≤ (L.map (pad es R t)).sum := by
  have := c.pad_balance
  omega

end RA.Realize.Critical
