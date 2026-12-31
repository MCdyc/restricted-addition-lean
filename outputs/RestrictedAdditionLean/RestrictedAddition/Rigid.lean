import RestrictedAddition.TriOrder
import RestrictedAddition.TriResult

namespace RA
open Grouped Tri

variable {es : History} {R L : List Nat} {n m : Nat}

/-- Necessary conditions for the new error bound to be attained. -/
structure Rigid (es : History) (R : List Nat) : Prop where
  ordered : ∃ T : List Nat, T.Perm R ∧ T.Pairwise (fun x y => (y,x) ∉ es)
  only_one : ∃ a ∈ R, ∀ x, Exposed es R x → x = a
  closed : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ¬Flow es a b c

theorem rigid_of_extreme {t : Nat} {M : Marks} {u : Nat} (w : Setup es L R t)
    (m : Allocation es L R t M) (e : Extreme es L R M u) : Rigid es R :=
  ⟨via_order w.hi w.hf (List.nodup_append.mp w.nd).1
      (fun _ a _ b _ c => no_via w m e a b c),
    ⟨u,e.mem,e.source⟩,fun _ a _ b _ c => no_flow w m e a b c⟩

theorem rigid_of_sharp (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (ne : R ≠ []) (small : R.length ≤ m)
    (sat : unitBound n m + unitBound (R.length-1) (R.length-1) ≤ es.length) :
    Rigid es R := by
  obtain ⟨T,w,_,len,sz⟩ := setup_for hm hi hf hr p hc
  obtain ⟨M,h⟩ := allocate w
  obtain ⟨v,e⟩ := (sharp_setup w (by omega)).2 ne
    (by rw [Nat.sub_add_cancel hm,← sz,← len]; exact sat) M h
  exact rigid_of_extreme w h e

theorem uniform_unrigid (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (ne : R ≠ []) (small : R.length ≤ m)
    (fail : ¬Rigid es R) :
    es.length + 1 ≤ unitBound n m + unitBound (R.length-1) (R.length-1) :=
  Nat.lt_of_not_ge (fun h => fail (rigid_of_sharp hm hi hf hr p hc ne small h))

/-- In the three-row case, any violation uses up the last spare unit. -/
theorem rigid_three (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) (bad : unitBound n m < es.length) :
    Rigid es R := by
  have large : 3 < m := Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt bad (small_rows_three hm h hi hf hr)
  apply rigid_of_sharp hm hi hf hr p hc (fun h => by simp [h] at three) (by omega)
  rw [three]
  exact bad

/-- It suffices that the three exceptional rows contain a directed
cycle. Their positions in the rest of the operation history are arbitrary. -/
theorem uniform_triangle {a b c : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (p : ([a,b,c]++L).Perm (List.range n)) (hc : CleanRows es L)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ca : (c,a) ∈ es) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨T,perm,ho⟩ := (rigid_three hm hi hf hr p hc rfl bad).ordered
  have nd := perm.symm.nodup (List.nodup_append.mp (p.symm.nodup List.nodup_range)).1
  have aT : a ∈ T := perm.symm.subset (by simp)
  have bT : b ∈ T := perm.symm.subset (by simp)
  have cT : c ∈ T := perm.symm.subset (by simp)
  have x := order_lt nd ho aT bT (hi _ ab).2.2 ab
  have y := order_lt nd ho bT cT (hi _ bc).2.2 bc
  have z := order_lt nd ho cT aT (hi _ ca).2.2 ca
  omega

theorem uniform_flow {a b c : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (p : ([a,b,c]++L).Perm (List.range n)) (hc : CleanRows es L)
    (h : Flow es a b c) : es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  exact (rigid_three hm hi hf hr p hc rfl bad).closed a (by simp) b (by simp) c (by simp) h

end RA
