import RestrictedAddition.TripleLocal

namespace RA
open Grouped

private theorem diagonal_step {r : Nat} (hr : 0 < r) :
    unitBound r r = unitBound (r-1) (r-1) + (r-1) := by
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.add_sub_cancel,diagonal_bound,diagonal_bound,List.range_succ,
      List.sum_append,List.sum_singleton]

/-- The triple bound saves one unit of the diagonal allowance. -/
theorem Grouped.triple_setup {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) (large : 3 ≤ R.length) (sm : 3 ≤ t) (small : R.length ≤ t+1) :
    ((R++L).map (deg es)).sum + 1 ≤
      unitBound (R.length+L.length) (t+1) + unitBound (R.length-1) (R.length-1) := by
  obtain ⟨_,m⟩ := allocate w
  have cost := (allocation_triples w m sm large).1
  have room := room_finish w small
  have step := diagonal_step (r:=R.length) (by omega)
  have sum := unitBound_identity (Nat.le_refl R.length)
  have prod : R.length*(R.length-1) + R.length = R.length*R.length := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [List.map_append,List.sum_append]
  omega

theorem uniform_triple_gap {n m : Nat} {es : History} {r : Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (limit : ∀ D B, CriticalBlock n m es D B → (exceptions n (Pair.induced es B)).length ≤ r) :
    es.length ≤ unitBound n m + (unitBound (r-1) (r-1) - 1) := by
  by_cases low : m ≤ 3
  · have := small_rows_three hm low hi hf hr
    omega
  by_cases big : m < r
  · have bound := uniform_gap hm hi hf hr
    have step := diagonal_step hm
    have mono := tri_le_tri (a:=m) (b:=r-1) (by omega)
    omega
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,b,loss,crit⟩ := critical_loss_at hm hi hf hr bad
  have sub : B ⊆ List.range n := fun _ hb => b.sub (List.mem_append.mpr (.inr hb))
  obtain ⟨L,p,hc⟩ := split_block hi (List.nodup_append.mp b.nd).2.1 sub
  obtain ⟨fs,fi,ff,fr,pm,fc,_,cost⟩ := attach_block hi hf hr b p hc
  obtain ⟨T,w,_,len,sz⟩ := local_setup hm fi ff fr b.nd pm fc
  have few := limit D B b
  have bound := triple_setup w crit.many (by omega) (by omega)
  rw [Nat.sub_add_cancel hm,← sz,← len] at bound
  have mono := tri_le_tri (Nat.sub_le_sub_right few 1)
  omega

end RA
