import RestrictedAddition.RemainingFour

namespace RA.Grouped

/-- Labels from A reaching v without a direct transfer. -/
def unseen (es : History) (A : List Nat) (v : Nat) :=
  (A.filter (fun x => reaches x v es && !decide ((x,v) ∈ es))).length

/-- Project to B and the ordinary rows. Reserve one place for each distinct
    label of A known by the row, including all indirectly received labels. -/
theorem full_project {es : History} {L R A B : List Nat} {t : Nat}
    (w : Setup es L R t) (p : (A++B).Perm R) :
    ∃ d : Nat → Nat, (∀ y ∈ B, d y ≤ A.length) ∧
      (∀ y ∈ B, deg es y + unseen es A y =
        deg (Pair.induced es (B++L)) y + d y) ∧
      (∀ i ∈ B++L, ∃ S : List Nat, (∀ z, path z i (Pair.induced es (B++L)) → z ∈ S) ∧
        S.length + d i ≤ t+1) ∧
      (∀ i ∈ L, ordinary (Pair.induced es (B++L)) L i = ordinary es L i) ∧
      CleanRows (Pair.induced es (B++L)) L ∧
      inside (B++L) (Pair.induced es (B++L)) := by
  have fit : Fits es L B [] A.length A.length := by simp [Fits,sends]
  obtain ⟨_,_,_,_,ord,clean,ins⟩ :=
    project w (by simpa using p : (A++B++[]).Perm R) fit
  let V := B++L
  let C (i : Nat) := A.filter (fun z => reaches z i es)
  have perm : (A++V).Perm (R++L) := by simpa [V] using p.append_right L
  obtain ⟨na,nv,dis⟩ := List.nodup_append.mp (perm.symm.nodup w.nd)
  have sl : (Pair.induced es V).Sublist es := List.filter_sublist
  have hf : fresh (Pair.induced es V) := List.Pairwise.sublist sl w.hf
  have mem {i z : Nat} : z ∈ C i ↔ z ∈ A ∧ path z i es := by
    simp [C,reaches_spec]
  refine ⟨fun i => (C i).length,fun _ _ => List.length_filter_le _ _,?_,?_,ord,clean,ins⟩
  · intro y hy
    have yv : y ∈ V := List.mem_append.mpr (.inl hy)
    let U := A.filter (fun z => reaches z y es && !decide ((z,y) ∈ es))
    have miss {z : Nat} : z ∈ U ↔ z ∈ A ∧ path z y es ∧ (z,y) ∉ es := by
      simp [U,reaches_spec]
    have left : (senders y es ++ U).Nodup := by
      refine List.nodup_append.mpr ⟨senders_nodup w.hf y,na.filter _,?_⟩
      intro x hx z hz eq
      subst z
      exact (miss.mp hz).2.2 (mem_senders.mp hx)
    have right : (senders y (Pair.induced es V) ++ C y).Nodup := by
      refine List.nodup_append.mpr ⟨senders_nodup hf y,na.filter _,?_⟩
      intro x hx z hz eq
      exact dis z (mem.mp hz).1 x (ins _ (mem_senders.mp hx)).1 eq.symm
    have pm := (List.perm_ext_iff_of_nodup left right).mpr (by
      intro z
      simp only [List.mem_append,mem_senders,miss,mem]
      constructor
      · rintro (e | ⟨ha,hp,_⟩)
        · rcases List.mem_append.mp (perm.mem_iff.mpr (w.hi _ e).1) with ha | hv
          · exact .inr ⟨ha,pathOfEdge e⟩
          · exact .inl (List.mem_filter.mpr ⟨e,decide_eq_true ⟨hv,yv⟩⟩)
        · exact .inr ⟨ha,hp⟩
      · rintro (e | ⟨ha,hp⟩)
        · exact .inl (sl.subset e)
        · by_cases edge : (z,y) ∈ es
          · exact .inl edge
          · exact .inr ⟨ha,hp,edge⟩)
    have eq := pm.length_eq
    rw [List.length_append,List.length_append] at eq
    exact eq
  · intro i hi
    obtain ⟨T,cover,sz⟩ := w.cap i (perm.mem_iff.mp (List.mem_append_right A hi))
    let S := V.filter (fun z => decide (z ∈ T))
    refine ⟨S,fun z h => List.mem_filter.mpr ⟨source_mem ins hi h,
      decide_eq_true (cover z (pathMono sl h))⟩,?_⟩
    have nd : (S ++ C i).Nodup := List.nodup_append.mpr
      ⟨nv.filter _,na.filter _,fun x hx z hz => (dis z (mem.mp hz).1 x
        (List.mem_filter.mp hx).1).symm⟩
    have sub : S ++ C i ⊆ T := by
      intro z hz
      rcases List.mem_append.mp hz with hs | hc
      · exact of_decide_eq_true (List.mem_filter.mp hs).2
      · exact cover z (mem.mp hc).2
    simpa only [List.length_append] using Nat.le_trans (nd.length_le_of_subset sub) sz

end RA.Grouped
