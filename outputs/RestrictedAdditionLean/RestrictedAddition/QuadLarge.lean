import RestrictedAddition.QuadBound

namespace RA.Quad

/-- In a topological order of the ordinary rows, a prefix receives no
labels from its complementary suffix. At most the final n - h + 1
ordinary rows can therefore reach the threshold h. -/
theorem large_rows {V R L : List Nat} {es : History} {h : Nat}
    (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (p : (R++L).Perm V) (hc : CleanRows es L) (far : h+3 ≤ V.length) :
    (V.filter (fun i => decide (h ≤ width V es i))).length ≤
      V.length-h+1+R.length := by
  have dn := (List.nodup_append.mp (p.symm.nodup nd)).2.1
  obtain ⟨T,perm,ord⟩ := direct_order hi hf (fun x y _ hy => hc x y hy) dn
  let k := h - (R.length + 1)
  let A := T.take k
  let B := T.drop k
  have split : A ++ B = T := List.take_append_drop k T
  have all : (R ++ (A ++ B)).Perm V := by
    rw [split]
    exact (perm.append_left R).trans p
  have ban : ∀ i ∈ A, ∀ x ∈ B, (x,i) ∉ es :=
    (List.pairwise_append.mp (split.symm ▸ ord :
      (A ++ B).Pairwise (fun i x => (x,i) ∉ es))).2.2
  have sub : V.filter (fun i => decide (h ≤ width V es i)) ⊆ R ++ B := by
    intro i mem
    obtain ⟨iv,big⟩ := List.mem_filter.mp mem
    have high := of_decide_eq_true big
    rcases List.mem_append.mp (all.symm.subset iv) with ir | it
    · exact List.mem_append_left _ ir
    rcases List.mem_append.mp it with ia | ib
    · have il := perm.subset (split ▸ it : i ∈ T)
      have cover : width V es i ≤ (R ++ A).length := by
        refine (width_spec nd hi iv).mpr ⟨R ++ A,?_,Nat.le_refl _⟩
        intro x xi
        by_cases eq : x = i
        · exact List.mem_append_right R (eq.symm ▸ ia)
        rcases List.mem_append.mp (all.symm.subset (Grouped.source_mem hi iv xi)) with xr | xt
        · exact List.mem_append_left _ xr
        rcases List.mem_append.mp xt with xa | xb
        · exact List.mem_append_right _ xa
        · exact (ban i ia x xb (hc x i il eq xi)).elim
      rw [List.length_append] at cover
      have pos : 0 < A.length := List.length_pos_of_mem ia
      have size : A.length ≤ h - (R.length + 1) := List.length_take_le k T
      omega
    · exact List.mem_append_right _ ib
  have bound := List.Nodup.length_le_of_subset (nd.filter _) sub
  have size := ((perm.append_left R).trans p).length_eq
  rw [List.length_append] at size
  rw [List.length_append,show B = T.drop k from rfl,List.length_drop] at bound
  unfold k at bound
  omega

end RA.Quad
