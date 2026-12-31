import RestrictedAddition.PadGap

namespace RA.Realize
open Grouped Pair

variable {es : History} {L R X T V K : List Nat} {t δ i : Nat}

/-- Unused unordered pairs from i to R. We apply this with i outside R. -/
def holes (es : History) (R : List Nat) (i : Nat) : Nat :=
  (R.filter fun x => decide ((i,x) ∉ es ∧ (x,i) ∉ es)).length

/-- The ordinary contribution exceeding t minus the number of distinguished rows. -/
def extra (es : History) (L R : List Nat) (t i : Nat) : Nat :=
  ordinary es L i + R.length - t

theorem hole_balance (hi : inside V es) (hf : fresh es) (R : List Nat) (i : Nat) :
    holes es R i + sends es R i + (R.map (sends es [i])).sum = R.length := by
  induction R with
  | nil => simp [holes,sends]
  | cons x R ih =>
    by_cases e : (i,x) ∈ es
    · have f := fresh_asymm hf (hi _ e).2.2 e
      simp [holes,sends,e,f] at ih ⊢
      omega
    · by_cases f : (x,i) ∈ es <;> simp [holes,sends,e,f] at ih ⊢ <;> omega

private theorem send_cons (es : History) (R X : List Nat) (i : Nat) :
    (R.map (sends es (i::X))).sum =
      (R.map (sends es [i])).sum + (R.map (sends es X)).sum := by
  rw [← sum_plus]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases e : (i,x) ∈ es <;> simp [sends,e,Nat.add_comm]

theorem group_balance (w : Setup es L R t) (X : List Nat) :
    (X.map (holes es R)).sum + (R.map (sends es X)).sum =
      (X.map (room es R t)).sum + (X.map (extra es L R t)).sum := by
  induction X with
  | nil => simp [show sends es [] = (fun _ => 0) from rfl,List.map_const',List.sum_replicate_nat]
  | cons i X ih =>
    have h := hole_balance w.hi w.hf R i
    have p := degree_parts w i
    rw [List.map_cons,List.sum_cons,send_cons,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    have q : holes es R i + (R.map (sends es [i])).sum =
        room es R t i + extra es L R t i := by
      unfold room extra
      have bound : deg es i ≤ t := by
        by_cases iv : i ∈ R++L
        · have := (degree_width w.nd w.hi w.hf iv).1
          have := (width_spec w.nd w.hi iv).mpr (w.cap i iv)
          omega
        have eq : senders i es = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          exact fun x m => iv (w.hi _ (mem_senders.mp m)).2.1
        simp [deg,eq]
      omega
    omega

theorem induced_send_total (nd : K.Nodup) (hi : inside V es) (hf : fresh es) :
    (K.map (sends es K)).sum = (induced es K).length := by
  have ni := Quad.inside_induced hi K
  have nf : fresh (induced es K) := hf.sublist List.filter_sublist
  rw [← degree_sum_on nd ni]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi'
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nd.filter _) (senders_nodup nf i)).mpr
  intro x
  simp [mem_senders,induced,hi',and_comm]

theorem induced_add (nd : (i::R).Nodup) (hi : inside V es) (hf : fresh es) :
    (induced es (i::R)).length + holes es R i = (induced es R).length + R.length := by
  have ne : (i,i) ∉ es := fun e => (hi _ e).2.2 rfl
  rw [← induced_send_total nd hi hf,← induced_send_total (List.nodup_cons.mp nd).2 hi hf,
    List.map_cons,List.sum_cons,send_cons]
  have a : sends es (i::R) i = sends es R i := by simp [sends,ne]
  rw [a]
  have := hole_balance hi hf R i
  omega

namespace Critical

/-- The sum of all ordinary extra slots is precisely the number of missing
pairs with at least one distinguished endpoint, plus the local discrepancy. -/
theorem discrepancy_total (w : Setup es L R t)
    (eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum) :
    (L.map (extra es L R t)).sum + (induced es R).length =
      unitBound R.length R.length + (L.map (holes es R)).sum + δ := by
  obtain ⟨nr,nl,_⟩ := List.nodup_append.mp w.nd
  have same : R.map (deg es) =
      R.map (fun i => sends es R i + sends es L i) := by
    apply List.map_congr_left
    intro i _
    rw [degree_parts w]
    congr 1
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup ((senders_nodup w.hf i).filter _) (nl.filter _)).mpr
    intro x
    simp [mem_senders,and_comm]
  rw [same,sum_plus,induced_send_total nr w.hi w.hf] at eq
  have := group_balance w L
  omega

theorem holes_total (c : Critical es L R t δ) :
    (L.map (extra es L R t)).sum + (induced es R).length =
      unitBound R.length R.length + (L.map (holes es R)).sum + δ := discrepancy_total c.setup c.eq

/-- All nonempty deletions impose a capacity inequality. A deleted row
with extra slots can pay for its own holes. Every other slot used to meet
the bound needs a transfer into a surviving high ordinary row. -/
theorem hole_cut (c : Critical es L R t δ) (part : (X++T).Perm L) (ne : X ≠ []) :
    (X.map (holes es R)).sum + δ ≤ (X.map (extra es L R t)).sum +
      (T.map (fun j => min (sends es X j) (extra es L R t j))).sum := by
  have a := local_delete_ord c.setup c.miniL c.eq part ne
  have b := group_balance c.setup X
  unfold extra at *
  omega

theorem low_cut (c : Critical es L R t δ) (part : (X++T).Perm L) (ne : X ≠ [])
    (low : ∀ i ∈ X, ordinary es L i + R.length ≤ t) :
    (X.map (holes es R)).sum + δ ≤
      (T.map (fun j => min (sends es X j) (extra es L R t j))).sum := by
  have z : X.map (extra es L R t) = X.map (fun _ => 0) := by
    apply List.map_congr_left
    exact fun i h => Nat.sub_eq_zero_of_le (low i h)
  have h := c.hole_cut part ne
  simpa only [z,List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add] using h

private theorem single_count (es : History) (L R T : List Nat) (t i : Nat) :
    (T.map (fun j => min (sends es [i] j) (extra es L R t j))).sum =
      (T.filter (fun j => decide ((i,j) ∈ es ∧ t < ordinary es L j + R.length))).length := by
  induction T with
  | nil => rfl
  | cons j T ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases e : (i,j) ∈ es <;> by_cases h : t < ordinary es L j + R.length <;>
      simp [sends,extra,e,h] <;> omega

theorem low_targets (c : Critical es L R t δ) (hi : i ∈ L)
    (low : ordinary es L i + R.length ≤ t) :
    holes es R i + δ ≤ ((L.erase i).filter
      (fun j => decide ((i,j) ∈ es ∧ t < ordinary es L j + R.length))).length := by
  have p : ([i] ++ L.erase i).Perm L := (List.perm_cons_erase hi).symm
  have a := c.low_cut p (by simp) (by simpa using low)
  rw [single_count,List.map_singleton,List.sum_singleton] at a
  exact a

end Critical
end RA.Realize
