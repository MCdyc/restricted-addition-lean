import RestrictedAddition.ActualExtra

namespace RA.Realize.CoreCut
open Grouped Pair

variable {V L R A B X Y : List Nat} {es : History} {h k t : Nat}

private theorem reduce_room (g : History) (p : (A++B).Perm R) (j i : Nat) :
    room g A j i = min (A.length - sends g A i) (room g R j i) := by
  have eq : sends g R i = sends g A i + sends g B i := by
    unfold sends
    rw [← (p.filter _).length_eq,List.filter_append,List.length_append]
  have := p.length_eq
  rw [List.length_append] at this
  have sb : sends g B i ≤ B.length := List.length_filter_le _ _
  unfold room
  omega

/-- Joint cut in a possibly overflowing original history. Neither the cut
nor its right side refers to the auxiliary vertices of the projection. -/
theorem actual_joint (b : Loss V es h) (part : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length)
    (amount : k ≤ es.length - (unitBound V.length h + rowOverflow V es h) ∨
      (L.map (room es R (h-1))).sum + (R.map fun i => width V es i - h).sum +
        unitBound R.length R.length + k ≤ (R.map (deg es)).sum)
    (p : (A++B).Perm R) (q : (X++Y).Perm L) (left : A ≠ []) (right : B ≠ []) :
    k + (B.map (unseen es A)).sum + (X.map (room es A (h-1))).sum ≤
      (A.map (sends es (B++X))).sum +
      (Y.map (fun i => min (sends es (B++X) i) (spare es A (h-1) i))).sum := by
  obtain ⟨_,T,j,w,sm,_,⟨tail,rfl,ft⟩,⟨D,pm,out⟩,rm,_,_,_,_,upper,cost⟩ :=
    FourHidden.pad_preserve b.1 b.2.1 b.2.2.1 b.2.2.2.1 part hc
  have lim := room_finish w sm
  rw [List.map_append,List.sum_append] at cost
  have := b.2.2.2.2
  let d := (R.map (deg (es++tail))).sum -
    ((T.map (room (es++tail) R j)).sum + unitBound R.length R.length)
  have c : CoreCut (es++tail) T R j d :=
    ⟨w,sm,by unfold d; omega,by unfold d; omega,prev⟩
  have kd : k ≤ d := by unfold d; omega
  have q' : (X++(Y++D)).Perm T := by
    rw [← List.append_assoc]
    exact (q.append_right D).trans pm.symm
  have pay := c.joint_cut p q' left right
  have av : A ⊆ V := fun _ m => part.subset (List.mem_append_left L (p.subset (List.mem_append_left B m)))
  have mix : B++X ⊆ V := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · exact part.subset (List.mem_append_left L (p.subset (List.mem_append_right A h)))
    · exact part.subset (List.mem_append_right R (q.subset (List.mem_append_left Y h)))
  have send (C : List Nat) (cv : C ⊆ V) : sends (es++tail) C = sends es C := by
    funext i
    unfold sends
    congr 1
    exact List.filter_congr fun x hx => by simp [ft x (cv hx) i]
  have same (i : Nat) (il : i ∈ L) : room (es++tail) A j i = room es A (h-1) i := by
    rw [reduce_room _ p,reduce_room es p,rm i il,send A av]
  have xeq : X.map (room (es++tail) A j) = X.map (room es A (h-1)) :=
    List.map_congr_left (fun i hi => same i (q.subset (List.mem_append_left Y hi)))
  have yeq : Y.map (fun i => min (sends es (B++X) i) (spare (es++tail) A j i)) =
      Y.map (fun i => min (sends es (B++X) i) (spare es A (h-1) i)) := by
    apply List.map_congr_left
    intro i hi
    unfold spare
    rw [same i (q.subset (List.mem_append_right X hi)),send A av]
  have deq : D.map (fun i => min (sends es (B++X) i) (spare (es++tail) A j i)) =
      D.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    have z : sends es (B++X) i = 0 := by
      unfold sends
      rw [List.filter_eq_nil_iff.mpr (by
        intro x _ e
        exact out i hi (b.2.1 _ (show (x,i) ∈ es from of_decide_eq_true e)).2.1)]
      rfl
    omega
  rw [List.map_append,List.sum_append,send _ mix,funext (unseen_tail b.2.1 ft av),
    xeq,yeq,deq,List.map_const',List.sum_replicate_nat] at pay
  omega

/-- Keep only ordinary rows that can pay for an incoming transfer to A.
All remaining terms on the right count actual edges into A. -/
theorem crossing (b : Loss V es h) (part : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length)
    (p : (A++B).Perm R) (left : A ≠ []) (right : B ≠ []) :
    let X := L.filter fun i => decide (0 < spare es A (h-1) i)
    (es.length - (unitBound V.length h + rowOverflow V es h)) +
      (B.map (unseen es A)).sum + (X.map (room es A (h-1))).sum ≤
      (A.map (sends es (B++X))).sum := by
  let f := fun i => decide (0 < spare es A (h-1) i)
  let Y := L.filter (fun i => !f i)
  have pay := actual_joint b part hc prev (.inl (Nat.le_refl _)) p
    (List.filter_append_perm f L) left right
  have z : Y.map (fun i => min (sends es (B++L.filter f) i) (spare es A (h-1) i)) =
      Y.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    have lo := (List.mem_filter.mp hi).2
    simp [f] at lo
    omega
  rw [z,List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero] at pay
  exact pay

def full (es : History) (L : List Nat) (h : Nat) :=
  L.filter (fun i => decide (h ≤ deg es i + 1))

/-- A hidden outgoing label forces one further input from a distinguished
row or an ordinary row which has reached the threshold. -/
theorem full_inputs (b : Loss V es h) (part : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length) {x : Nat} (hx : x ∈ R) :
    (es.length - (unitBound V.length h + rowOverflow V es h)) +
      ((R.erase x).map (unseen es [x])).sum ≤ sends es (R.erase x ++ full es L h) x := by
  have big : 4 ≤ R.length := by
    obtain ⟨_,_,_,w,sm,fail⟩ := project b part hc
    exact four_or_more w sm fail
  have p : ([x]++R.erase x).Perm R := (List.perm_cons_erase hx).symm
  let f := fun i => decide (h ≤ deg es i + 1)
  let Y := L.filter (fun i => !f i)
  have pay := actual_joint b part hc prev (.inl (Nat.le_refl _)) p
    (List.filter_append_perm f L) (by simp)
    (List.length_pos_iff.mp (by rw [List.length_erase_of_mem hx]; omega))
  have z : Y.map (fun i => min (sends es (R.erase x++L.filter f) i) (spare es [x] (h-1) i)) =
      Y.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    have lo := (List.mem_filter.mp hi).2
    simp [f] at lo
    unfold spare room
    rw [List.length_singleton]
    omega
  rw [z,List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero,
    List.map_singleton,List.sum_singleton] at pay
  unfold full
  unfold f at pay
  omega

end RA.Realize.CoreCut
