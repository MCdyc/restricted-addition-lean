import RestrictedAddition.RealizeTail
import RestrictedAddition.GeneralBound
import RestrictedAddition.GeneralTwin
import RestrictedAddition.PeakSelect

namespace RA.Realize
open Grouped

variable {V L R D : List Nat} {es g : History} {t : Nat}

def Local (es : History) (L R : List Nat) (t : Nat) : Prop :=
  (R.map (deg es)).sum ≤ (L.map (room es R t)).sum + unitBound R.length R.length

def pad (es : History) (R : List Nat) (t i : Nat) :=
  t - deg es i - room es R t i

private theorem sender_floor {g : History} {B L : List Nat}
    (nd : (B++L).Nodup) (hf : fresh g) (i : Nat) :
    ordinary g L i + sends g B i ≤ deg g i := by
  let X := (senders i g).filter (fun j => decide (j ∈ L))
  let Y := B.filter (fun j => decide ((j,i) ∈ g))
  obtain ⟨bn,_,sep⟩ := List.nodup_append.mp nd
  have hn : (X++Y).Nodup := by
    refine List.nodup_append.mpr ⟨(senders_nodup hf i).filter _,bn.filter _,?_⟩
    intro x hx y hy eq
    exact sep _ (List.mem_filter.mp hy).1 _ (of_decide_eq_true (List.mem_filter.mp hx).2) eq.symm
  have sub : X++Y ⊆ senders i g := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (List.mem_filter.mp h).1
    · exact mem_senders.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  have le := hn.length_le_of_subset sub
  rw [List.length_append] at le
  exact le


theorem addon (w : Setup es L R t) {i : Nat} (extra : 0 < pad es R t i) :
    ordinary es L i + 1 + R.length + pad es R t i ≤ t+1 := by
  have := sender_floor w.nd w.hf i
  unfold pad room at *
  omega

theorem within (w : Setup es L R t) (sz : D.length+R.length=t+1) (i : Nat) :
    pad es R t i ≤ D.length := by
  by_cases q : 0 < pad es R t i
  · have := addon w q
    omega
  omega

theorem no_overflow (nd : V.Nodup) (hi : inside V g)
    (cap : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧ S.length ≤ t+1) :
    rowOverflow V g (t+1) = 0 := by
  have z : V.map (fun i => width V g i - (t+1)) = V.map (fun _ => 0) := by
    apply List.map_congr_left
    exact fun i h => Nat.sub_eq_zero_of_le ((width_spec nd hi h).mpr (cap i h))
  simp [rowOverflow,z,List.map_const',List.sum_replicate_nat]

theorem sum_pad (w : Setup es L R t) :
    (L.map (deg es)).sum + (L.map (room es R t)).sum +
      (L.map (pad es R t)).sum = L.length*t := by
  have all (i) (hi : i ∈ L) : deg es i ≤ t := by
    have hi' := List.mem_append_right R hi
    have a := (degree_width w.nd w.hi w.hf hi').1
    have b := (width_spec w.nd w.hi hi').mpr (w.cap i hi')
    omega
  have aux (X : List Nat) (sub : X ⊆ L) :
      (X.map (deg es)).sum + (X.map (room es R t)).sum +
        (X.map (pad es R t)).sum = X.length*t := by
    induction X with
    | nil => simp
    | cons i X ih =>
      obtain ⟨hi,rest⟩ := List.cons_subset.mp sub
      have step := ih rest
      have := all i hi
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      unfold pad room at *
      omega
  exact aux L (List.Subset.refl _)

private theorem cut_diagonal (a b : Nat) :
    unitBound (a+b) (a+b) = unitBound a a + (b*a + unitBound b b) := by
  rw [diagonal_bound,diagonal_bound,diagonal_bound]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,List.range_succ,List.range_succ,List.sum_append,
      List.sum_append,List.sum_singleton,List.sum_singleton,Nat.succ_mul]
    omega


theorem padded_balance (sz : D.length+R.length=t+1) :
    unitBound (D++(R++L)).length (t+1) = unitBound D.length D.length +
      R.length * D.length + unitBound R.length R.length + L.length*t := by
  have h := unitBound_identity (n:=(D++(R++L)).length) (m:=t+1) (by simp; omega)
  have k := unitBound_identity (n:=t+1) (Nat.le_refl _)
  have q := cut_diagonal D.length R.length
  rw [sz] at q
  rw [List.length_append,List.length_append,← Nat.add_assoc,sz,Nat.add_mul] at h
  simp only [Nat.add_sub_cancel] at h k
  rw [List.length_append,List.length_append,← Nat.add_assoc,sz]
  omega

/-- The difference in the local degree estimate is realized exactly
as the excess of a history. The new rows know all distinguished labels. -/
theorem realize (w : Setup es L R t) (nd : (D++(R++L)).Nodup) (sz : D.length+R.length=t+1) :
    ∃ g : History, inside (D++(R++L)) g ∧ fresh g ∧
      (∀ i ∈ D++(R++L), width (D++(R++L)) g i ≤ t+1) ∧
      g.length + ((L.map (room es R t)).sum + unitBound R.length R.length) =
        unitBound (D++(R++L)).length (t+1) + (R.map (deg es)).sum := by
  obtain ⟨g,gi,gf,gl,dd,rr,ll⟩ := tail w nd (d:=pad es R t) (fun i _ => within w sz i)
  refine ⟨g,gi,gf,?_,?_⟩
  · intro i hi
    apply (width_spec nd gi hi).mpr
    rcases List.mem_append.mp hi with hd | old
    · exact ⟨D++R,dd i hd,by simp only [List.length_append,sz,Nat.le_refl]⟩
    obtain ⟨S,cover,size⟩ := w.cap i old
    rcases List.mem_append.mp old with ir | il
    · exact ⟨S,fun x p => cover x (rr i ir x p),size⟩
    by_cases pos : 0 < pad es R t i
    · let A := (senders i es).filter fun x => decide (x ∈ L)
      refine ⟨(i::A) ++ (R ++ D.take (pad es R t i)),?_,?_⟩
      · intro x p
        rcases ll i il x p with q | ⟨_,m⟩
        · rcases List.mem_append.mp (source_mem w.hi (List.mem_append_right R il) q) with a | b
          · exact List.mem_append.mpr (.inr (List.mem_append_left _ a))
          apply List.mem_append_left
          by_cases e : x = i
          · simp [e]
          exact List.mem_cons.mpr (.inr (List.mem_filter.mpr
            ⟨mem_senders.mpr (w.hc x i il e q),decide_eq_true b⟩))
        · exact List.mem_append_right _ m
      · have := addon w pos
        simp only [List.length_append,List.length_cons,List.length_take]
        change ordinary es L i + 1 + _ ≤ _
        omega
    · exact ⟨S,fun x p => cover x ((ll i il x p).resolve_right (fun q => pos q.1)),size⟩
  · have e := degree_sum_on w.nd w.hi
    rw [List.map_append,List.sum_append] at e
    rw [padded_balance (L:=L) sz]
    have := sum_pad w
    omega

end RA.Realize
