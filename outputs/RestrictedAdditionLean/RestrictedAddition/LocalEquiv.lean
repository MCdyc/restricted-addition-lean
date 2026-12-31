import RestrictedAddition.RealizeCore
import RestrictedAddition.GeneralSplit
import RestrictedAddition.QuadScore

namespace RA.Realize
open Grouped

variable {V L R : List Nat} {es : History} {t h : Nat}

def AllLocal : Prop :=
  ∀ {g : History} {T B : List Nat} {j : Nat}, Setup g T B j → B.length ≤ j+1 → Local g T B j

theorem chooseD (w : Setup es L R t) (sm : R.length ≤ t+1) :
    ∃ D : List Nat, (D++(R++L)).Nodup ∧ D.length + R.length = t+1 := by
  refine ⟨List.range' ((R++L).sum+1) (t+1-R.length),
    List.nodup_append.mpr ⟨List.nodup_range',w.nd,?_⟩,by rw [List.length_range']; omega⟩
  intro x hx y hy eq
  obtain ⟨i,_,e⟩ := List.mem_range'.mp hx
  have := (List.perm_cons_erase hy).sum_nat
  rw [List.sum_cons] at this
  omega

theorem concrete (w : Setup es L R t) (sm : R.length ≤ t+1)
    (bad : ¬Local es L R t) :
    ∃ (D : List Nat) (g : History), D.length+R.length=t+1 ∧ Loss (D++(R++L)) g (t+1) ∧
      rowOverflow (D++(R++L)) g (t+1) = 0 ∧
      g.length + ((L.map (room es R t)).sum + unitBound R.length R.length) =
        unitBound (D++(R++L)).length (t+1) + (R.map (deg es)).sum := by
  obtain ⟨D,nd,sz⟩ := chooseD w sm
  obtain ⟨g,hi,hf,cap,eq⟩ := realize w nd sz
  have o := no_overflow nd hi (t:=t) (fun i h => (width_spec nd hi h).mp (cap i h))
  exact ⟨D,g,sz,⟨nd,hi,hf,Nat.zero_lt_succ _,by unfold Local at bad; omega⟩,o,eq⟩

theorem project (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L) :
    ∃ g T j, Setup g T R j ∧ R.length ≤ j+1 ∧ ¬Local g T R j := by
  obtain ⟨nd,hi,hf,pos,bad⟩ := b
  obtain ⟨g,T,j,w,small,_,_,cost⟩ := pad_any nd hi hf pos p hc
  refine ⟨g,T,j,w,small,?_⟩
  have bnd := room_finish w small
  rw [List.map_append,List.sum_append] at cost
  unfold Local
  omega

theorem uniform_iff_local : UniformSet ↔ AllLocal := by
  constructor
  · intro u g T B j w sm
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,_,⟨nd,hi,hf,pos,loss⟩,_⟩ := concrete w sm bad
    exact Nat.not_le_of_lt loss (overflow_of_uniform u nd hi hf pos)
  · intro q
    apply uniform_iff_sparse_core.mpr
    intro n V g h c eq
    obtain ⟨_,p,hc⟩ := split_exceptions c.nd c.sub c.hi
    have b : Loss V g h := ⟨c.nd,c.hi,c.hf,by have := c.large; omega,by omega⟩
    obtain ⟨_,_,_,w,sm,abs⟩ := project b p hc
    exact abs (q w sm)

def Full (es : History) (L R : List Nat) (t : Nat) : Prop :=
  unitBound (R++L).length (t+1) ≤
    (L.map (deg es)).sum + (L.map (room es R t)).sum + unitBound R.length R.length

theorem direct_loss (w : Setup es L R t) (full : Full es L R t) (bad : ¬Local es L R t) :
    Loss (R++L) es (t+1) := by
  have o := no_overflow w.nd w.hi w.cap
  have e := degree_sum_on w.nd w.hi
  rw [List.map_append,List.sum_append] at e
  unfold Full at full
  unfold Local at bad
  exact ⟨w.nd,w.hi,w.hf,Nat.zero_lt_succ _,by omega⟩

theorem full_at (w : Setup es L R t) (eq : R.length = t+1) : Full es L R t := by
  have h := padded_balance (D:=[]) (R:=R) (L:=L) (t:=t) (by simp [eq])
  have zero : L.map (pad es R t) = L.map (fun _ => 0) := by
    apply List.map_congr_left
    exact fun i _ => Nat.eq_zero_of_le_zero (within w (D:=[]) (by simp [eq]) i)
  have cost := sum_pad w
  rw [zero] at cost
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_zero] at cost
  simp only [List.nil_append,List.length_nil,Nat.mul_zero,show unitBound 0 0 = 0 from rfl] at h
  unfold Full
  omega

theorem four_or_more (w : Setup es L R t) (small : R.length ≤ t+1)
    (bad : ¬Local es L R t) : 4 ≤ R.length := by
  apply Nat.le_of_not_lt
  intro lt
  by_cases three : R.length = 3
  · by_cases sm : 3 ≤ t
    · apply bad
      unfold Local
      rw [three,show unitBound 3 3 = 3 by decide]
      exact triple_score w three sm
    obtain ⟨nd,hi,hf,pos,loss⟩ := direct_loss w (full_at w (by omega)) bad
    have := (sparse_of_overflow (k:=0) nd hi hf pos (List.Perm.refl (R++L)) w.hc loss).four
    omega
  apply bad
  unfold Local
  by_cases emp : R = []
  · simp [emp]
  obtain ⟨_,al⟩ := allocate w
  have h := (allocation_bound w al).1
  have ne : R.length ≠ 0 := fun he => emp (List.length_eq_zero_iff.mp he)
  rcases show R.length = 1 ∨ R.length = 2 by omega with h1 | h2
  · rw [h1] at h ⊢
    rw [show unitBound 1 1 = 0 by decide]
    omega
  · rw [h2] at h ⊢
    rw [show unitBound 2 2 = 1 by decide]
    omega

end RA.Realize
