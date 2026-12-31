import RestrictedAddition.Allocation

namespace RA.Grouped

/-- Besides the discarded direct senders, reserve one external place at v
    for the label x reaching v indirectly. The extra label consumes a place
    both in A and in the original path cover. -/
theorem hidden_project {es : History} {L R A B : List Nat} {t x v : Nat}
    (w : Setup es L R t) (p : (A++B).Perm R) (hx : x ∈ A) (hv : v ∈ B)
    (e : hidden es x v) :
    ∃ d : Nat → Nat, (∀ y ∈ B, d y ≤ A.length) ∧
      (∀ y ∈ B, deg es y + (if y=v then 1 else 0) =
        deg (Pair.induced es (B++L)) y + d y) ∧
      (∀ i ∈ B++L, ∃ S : List Nat, (∀ z, path z i (Pair.induced es (B++L)) → z ∈ S) ∧
        S.length + d i ≤ t+1) ∧
      (∀ i ∈ L, ordinary (Pair.induced es (B++L)) L i = ordinary es L i) ∧
      CleanRows (Pair.induced es (B++L)) L ∧
      inside (B++L) (Pair.induced es (B++L)) := by
  have fit : Fits es L B [] A.length A.length := by simp [Fits,sends]
  obtain ⟨d,lim,eq,cap,ord,clean,ins⟩ :=
    project w (by simpa using p : (A++B++[]).Perm R) fit
  let V := B++L
  have perm : (A++V).Perm (R++L) := by simpa [V] using p.append_right L
  obtain ⟨na,nv,dis⟩ := List.nodup_append.mp (perm.symm.nodup w.nd)
  have vv : v ∈ V := List.mem_append.mpr (.inl hv)
  let C := x :: A.filter (fun z => decide ((z,v) ∈ es))
  have cn : C.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,na.filter _⟩
    intro h
    exact e.2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have ca : C ⊆ A := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hx
    · exact (List.mem_filter.mp hz').1
  have charge : d v + 1 ≤ C.length := by
    have hn : (x :: senders v es).Nodup :=
      List.nodup_cons.mpr ⟨fun h => e.2 (mem_senders.mp h),senders_nodup w.hf v⟩
    have sub : x :: senders v es ⊆ senders v (Pair.induced es V) ++ C := by
      intro z hz
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact .inr List.mem_cons_self
      have he := mem_senders.mp hz'
      rcases List.mem_append.mp (perm.mem_iff.mpr (w.hi _ he).1) with ha | hl
      · exact .inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha,decide_eq_true he⟩))
      · exact .inl (mem_senders.mpr (List.mem_filter.mpr ⟨he,decide_eq_true ⟨hl,vv⟩⟩))
    have h := hn.length_le_of_subset sub
    rw [List.length_cons,List.length_append] at h
    change deg es v + 1 ≤ deg (Pair.induced es (B++L)) v + C.length at h
    rw [eq v hv] at h
    omega
  refine ⟨fun i => d i + if i=v then 1 else 0,?_,?_,?_,ord,clean,ins⟩
  · intro y hy
    by_cases hyv : y = v
    · subst y
      simpa using Nat.le_trans charge (cn.length_le_of_subset ca)
    · simpa [hyv] using lim y hy
  · intro y hy
    rw [eq y hy,Nat.add_assoc]
  · intro i hi
    by_cases hiv : i = v
    · subst i
      obtain ⟨T,cover,sz⟩ := w.cap v (perm.mem_iff.mp (List.mem_append_right A vv))
      let S := V.filter (fun z => decide (z ∈ T))
      have sl : (Pair.induced es V).Sublist es := List.filter_sublist
      refine ⟨S,fun z h => List.mem_filter.mpr ⟨source_mem ins vv h,
        decide_eq_true (cover z (pathMono sl h))⟩,?_⟩
      have nd : (C ++ S).Nodup := List.nodup_append.mpr
        ⟨cn,nv.filter _,fun _ hc _ hs => dis _ (ca hc) _ (List.mem_filter.mp hs).1⟩
      have sub : C ++ S ⊆ T := by
        intro z hz
        rcases List.mem_append.mp hz with hc | hs
        · rcases List.mem_cons.mp hc with rfl | he
          · exact cover _ e.1
          · exact cover _ (pathOfEdge (of_decide_eq_true (List.mem_filter.mp he).2))
        · exact of_decide_eq_true (List.mem_filter.mp hs).2
      have bound := Nat.le_trans (nd.length_le_of_subset sub) sz
      rw [List.length_append] at bound
      simp only [ite_true]
      omega
    · simpa [hiv] using cap i hi

end RA.Grouped

