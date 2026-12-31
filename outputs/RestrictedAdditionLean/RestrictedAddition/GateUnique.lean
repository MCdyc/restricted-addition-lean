import RestrictedAddition.Covered

namespace RA.Gate
open Pair Grouped

/-- Exactly one ordered pair of distinct exceptional vertices transmits
    a label in time without using that direct edge. -/
def SingleHidden (es : History) (R : List Nat) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ hidden es x y ∧
    ∀ a ∈ R, ∀ b ∈ R, a ≠ b → hidden es a b → a = x ∧ b = y

private theorem perm_triple {R : List Nat} {a b c : Nat}
    (nd : R.Nodup) (three : R.length = 3) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : [a,b,c].Perm R := by
  have dn : [a,b,c].Nodup := by simp [ab,ac,bc]
  have sub : [a,b,c] ⊆ R := by simp [List.cons_subset,ha,hb,hc]
  apply (List.perm_ext_iff_of_nodup dn nd).mpr
  intro j
  refine ⟨fun h => sub h,?_⟩
  intro hj
  apply Classical.byContradiction
  intro no
  have big := (List.nodup_cons.mpr ⟨no,dn⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨hj,sub⟩)
  simp [three] at big

theorem single_hidden {es : History} {L R : List Nat} (nd : R.Nodup) (three : R.length = 3)
    (s : SharpRows es R) (no : ¬ Covered es L R) : SingleHidden es R := by
  have hit : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ hidden es x y := by
    apply Classical.byContradiction
    intro none
    apply no
    left
    intro x hx y hy ne p
    exact Classical.byContradiction fun miss => none ⟨x,hx,y,hy,ne,p,miss⟩
  obtain ⟨x,hx,y,hy,xy,h⟩ := hit
  obtain ⟨u,_,only⟩ := s.only_one
  have xu := only x ⟨hx,y,hy,xy,h⟩
  refine ⟨x,hx,y,hy,xy,h,?_⟩
  intro a ha b hb ab hid
  have ax := (only a ⟨ha,b,hb,ab,hid⟩).trans xu.symm
  subst a
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro ne
  have perm := perm_triple nd three hb hy hx ne ab.symm xy.symm
  exact no (.inr (.inr ⟨b,y,x,perm,hid,h⟩))

theorem no_flex_of_single {n m : Nat} {es : History} {L R : List Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (p : (R++L).Perm (List.range n)) (hc : CleanRows es L) (three : R.length = 3)
    (bad : unitBound n m < es.length) : ∀ i ∈ L, ¬ Flexible es R (m-1) i := by
  have obs := three_obstruction hm hi hf hr p hc three bad
  have no : ¬Covered es L R := fun h =>
    Nat.not_le_of_lt bad (uniform_covered hm hi hf hr p hc three h)
  have nd := (List.nodup_append.mp (p.symm.nodup List.nodup_range)).1
  obtain ⟨x,hx,y,hy,xy,h,_⟩ := single_hidden nd three obs.sharp no
  exact fun i il f => (obs.flex i il f).1 x ⟨hx,y,hy,xy,h⟩

end RA.Gate

