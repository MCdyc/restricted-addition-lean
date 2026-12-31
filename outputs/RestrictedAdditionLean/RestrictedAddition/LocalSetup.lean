import RestrictedAddition.CompleteThree

namespace RA
open Grouped

variable {V R L : List Nat} {es : History} {m : Nat}

/-- Order the ordinary rows without changing the degree sum on V.
    No interval assumption on the labels is needed. -/
theorem local_setup (hm : 0 < m) (hi : inside V es) (hf : fresh es)
    (hr : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m)
    (nd : V.Nodup) (p : (R++L).Perm V) (hc : CleanRows es L) :
    ∃ T, Setup es T R (m-1) ∧ T.Perm L ∧
      (V.map (deg es)).sum = ((R++T).map (deg es)).sum ∧ V.length = R.length+T.length := by
  obtain ⟨T,u,ho⟩ := direct_order (W:=L) hi hf (fun x y _ h => hc x y h)
    (List.nodup_append.mp (p.symm.nodup nd)).2.1
  have pm := (u.append_left R).trans p
  refine ⟨T,⟨?_,hf,pm.symm.nodup nd,ho,fun x y h => hc x y (u.subset h),?_⟩,u,
    (pm.symm.map (deg es)).sum_nat,?_⟩
  · intro e he
    obtain ⟨x,y,ne⟩ := hi _ he
    exact ⟨pm.symm.subset x,pm.symm.subset y,ne⟩
  · rw [Nat.sub_add_cancel hm]
    exact fun i h => hr i (pm.subset h)
  · simpa only [List.length_append] using pm.length_eq.symm

/-- On an arbitrary vertex list, three distinguished rows with every
    pair used still satisfy the exact greedy inequality. -/
theorem local_complete (hm : 0 < m) (hi : inside V es) (hf : fresh es)
    (hr : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m)
    (nd : V.Nodup) (p : (R++L).Perm V) (hc : CleanRows es L)
    (three : R.length = 3) (small : 3 ≤ m) (full : CompletePairs es R) :
    (V.map (deg es)).sum ≤ unitBound V.length m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨T,w,_,len,sz⟩ := local_setup hm hi hf hr nd p hc
  obtain ⟨M,h⟩ := allocate w
  have ne : R ≠ [] := fun h => by simp [h] at three
  obtain ⟨v,e⟩ := (sharp_setup w (by omega)).2 ne (by
    rw [Nat.sub_add_cancel hm,← sz,← len,three]
    exact bad) M h
  obtain ⟨U,u,ho⟩ := (rigid_of_extreme w h e).ordered
  have size := u.length_eq.trans three
  match U with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at size
  | [a,b,c] =>
    have pm := (u.append_right L).trans p
    have nd3 := (List.nodup_append.mp (pm.symm.nodup nd)).1
    have ar : a ∈ R := u.subset (by simp)
    have br : b ∈ R := u.subset (by simp)
    have cr : c ∈ R := u.subset (by simp)
    simp [List.pairwise_cons] at ho
    simp at nd3
    have ab := (full a ar b br nd3.1.1).resolve_right ho.1.1
    have bc := (full b br c cr nd3.2).resolve_right ho.2
    have ac := (full a ar c cr nd3.1.2).resolve_right ho.1.2
    obtain ⟨Y,z,_,total,card⟩ := local_setup hm hi hf hr nd pm hc
    obtain ⟨d,S,cert⟩ := Tour.build z ab bc ac
    have bound := Tour.tour_count z cert (Tour.all_safe d) ab bc ac
    have cost := Tour.tour_charge z cert (Tour.all_enough d)
    have pay := room_finish z (by change 3 ≤ m-1+1; omega)
    rw [Nat.sub_add_cancel hm,← card,show [a,b,c].length = 3 from rfl,
      show unitBound 3 3 = 3 from rfl] at pay
    rw [List.map_append,List.sum_append] at total
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at total
    omega

end RA

