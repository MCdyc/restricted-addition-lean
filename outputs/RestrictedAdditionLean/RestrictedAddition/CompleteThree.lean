import RestrictedAddition.TourTables
import RestrictedAddition.TourCount
import RestrictedAddition.TourBuild
import RestrictedAddition.TourCharge
import RestrictedAddition.Rigid

namespace RA
open Grouped

variable {es : History} {n m a b c : Nat} {L R : List Nat}

/-- A transitive triangle may be interleaved arbitrarily with all other calls. -/
theorem uniform_transitive (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (p : ([a,b,c]++L).Perm (List.range n)) (hc : CleanRows es L)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    es.length ≤ unitBound n m := by
  by_cases sm : m ≤ 3
  · exact small_rows_three hm sm hi hf hr
  obtain ⟨T,w,_,len,sz⟩ := setup_for hm hi hf hr p hc
  obtain ⟨d,S,h⟩ := Tour.build w ab bc ac
  have bound := Tour.tour_count w h (Tour.all_safe d) ab bc ac
  have cost := Tour.tour_charge w h (Tour.all_enough d)
  have pay := room_finish w (by change 3 ≤ m-1+1; omega)
  rw [Nat.sub_add_cancel hm, ← sz, show [a,b,c].length = 3 from rfl,
    show unitBound 3 3 = 3 from rfl] at pay
  rw [List.map_append,List.sum_append] at len
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at len
  omega

def CompletePairs (es : History) (R : List Nat) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a,b) ∈ es ∨ (b,a) ∈ es

/-- For three specified rows it suffices that all three unordered pairs
occur. There is no restriction on the strongly connected components. -/
theorem uniform_three_complete (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) (full : CompletePairs es R) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨T,u,ho⟩ := (rigid_three hm hi hf hr p hc three bad).ordered
  have len := u.length_eq.trans three
  match T with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  | [a,b,c] =>
    have pm := (u.append_right L).trans p
    have nd := (List.nodup_append.mp (pm.symm.nodup List.nodup_range)).1
    have ar : a ∈ R := u.subset (by simp)
    have br : b ∈ R := u.subset (by simp)
    have cr : c ∈ R := u.subset (by simp)
    simp [List.pairwise_cons] at ho
    simp at nd
    have ab := (full a ar b br nd.1.1).resolve_right ho.1.1
    have bc := (full b br c cr nd.2).resolve_right ho.2
    have ac := (full a ar c cr nd.1.2).resolve_right ho.1.2
    exact Nat.not_le_of_lt bad (uniform_transitive hm hi hf hr pm hc ab bc ac)

theorem uniform_complete_exceptions (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (three : (exceptions n es).length = 3)
    (full : CompletePairs es (exceptions n es)) : es.length ≤ unitBound n m := by
  obtain ⟨L,p,hc⟩ := exceptional_split hi
  exact uniform_three_complete hm hi hf hr p hc three full

end RA
