import RestrictedAddition.DirectOrder

namespace RA

private theorem count_excluding {L R K : List Nat} {i : Nat} {es : History}
    (h : inside (R ++ L) es) (hf : fresh es)
    (hk : K.Nodup) (hkr : K ⊆ R) (hke : ∀ z ∈ K, z ∉ senders i es) :
    (senders i es).length + K.length ≤
      ((senders i es).filter (fun j => decide (j ∈ L))).length + R.length := by
  let p (j : Nat) := decide (j ∈ L)
  let T := (senders i es).filter (fun j => !p j)
  have inc : T ⊆ R := by
    intro z hz
    obtain ⟨hs,hn⟩ := List.mem_filter.mp hz
    have he : z ∈ R ++ L := (h (z,i) (mem_senders.mp hs)).1
    exact (List.mem_append.mp he).resolve_right (by simpa [p] using hn)
  have nd : (T ++ K).Nodup := by
    refine List.nodup_append.mpr ⟨(senders_nodup hf i).filter _,hk,?_⟩
    intro x hx z hz e
    subst z
    exact hke _ hz (List.mem_filter.mp hx).1
  have bound := nd.length_le_of_subset (List.append_subset.mpr ⟨inc,hkr⟩)
  have len : ((senders i es).filter p ++ T).length = (senders i es).length :=
    (List.filter_append_perm p _).length_eq
  rw [List.length_append] at len bound
  change (senders i es).length + K.length ≤ ((senders i es).filter p).length + R.length
  omega

/-- Senders in L occur before i. The remaining ones cannot use the
reserved vertices K, so they fit into at most |R| minus |K| places. -/
theorem extra_slots {L R K : List Nat} {i : Nat} {es : History}
    (h : inside (R ++ L) es) (hf : fresh es) (hd : (R ++ L).Nodup)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) (hi : i ∈ L)
    (hk : K.Nodup) (hkr : K ⊆ R) (hke : ∀ z ∈ K, z ∉ senders i es) :
    (senders i es).length + K.length ≤ L.idxOf i + R.length := by
  have ne : (i,i) ∉ es := fun he => (h (i,i) he).2.2 rfl
  have order := order_predecessors (List.nodup_append.mp hd).2.1 ho hf hi ne
  exact Nat.le_trans (count_excluding h hf hk hkr hke) (Nat.add_le_add_right order _)

/-- Every sender beyond the other vertices of R must come from L. -/
theorem core_count {L R : List Nat} {v : Nat} {es : History}
    (h : inside (R ++ L) es) (hf : fresh es) (hd : (R ++ L).Nodup)
    (hv : v ∈ R) :
    (senders v es).length - (R.length-1) ≤
      ((senders v es).filter (fun i => decide (i ∈ L))).length := by
  have sub : [v].Sublist R := List.singleton_sublist.mpr hv
  have hk := List.Nodup.sublist sub (List.nodup_append.mp hd).1
  have hke : ∀ z ∈ [v], z ∉ senders v es := by
    intro z hz hs
    have eq : z = v := List.mem_singleton.mp hz
    subst z
    exact (h (v,v) (mem_senders.mp hs)).2.2 rfl
  have bound := count_excluding h hf hk sub.subset hke
  simp only [List.length_singleton] at bound
  omega

end RA
