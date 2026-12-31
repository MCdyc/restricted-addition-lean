import RestrictedAddition.AllocationBound

namespace RA

/-- The number of distinct vertices of V whose initial labels reach i. -/
def width (V : List Nat) (es : History) (i : Nat) : Nat :=
  (V.filter (fun x => reaches x i es)).length

theorem width_spec {V : List Nat} {es : History} {i k : Nat}
    (nd : V.Nodup) (hi : inside V es) (h : i ∈ V) :
    width V es i ≤ k ↔ ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ k := by
  let T := V.filter (fun x => reaches x i es)
  constructor
  · intro bound
    refine ⟨T,?_,bound⟩
    exact fun x hp => List.mem_filter.mpr
      ⟨Grouped.source_mem hi h hp,(reaches_spec x i es).mpr hp⟩
  · rintro ⟨S,cover,size⟩
    have hn : T.Nodup := nd.filter _
    have sub : T ⊆ S := fun x hx =>
      cover x ((reaches_spec x i es).mp (List.mem_filter.mp hx).2)
    exact Nat.le_trans (hn.length_le_of_subset sub) size

theorem width_le (V : List Nat) (es : History) (i : Nat) :
    width V es i ≤ V.length :=
  List.length_filter_le _ _

/-- Every direct sender contributes a distinct label different from i.
    Equality leaves no room for a label known only indirectly. -/
theorem degree_width {B : List Nat} {es : History} {i : Nat}
    (nd : B.Nodup) (hi : inside B es) (hf : fresh es) (h : i ∈ B) :
    Grouped.deg es i + 1 ≤ width B es i ∧
      (Grouped.deg es i + 1 = width B es i →
        ∀ x, x ≠ i → path x i es → (x,i) ∈ es) := by
  obtain ⟨S,cover,sz⟩ := (width_spec nd hi h).mp (Nat.le_refl _)
  have hn : (i :: senders i es).Nodup := List.nodup_cons.mpr
    ⟨fun mem => (hi _ (mem_senders.mp mem)).2.2 rfl,senders_nodup hf i⟩
  have sub : i :: senders i es ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · exact cover _ (pathRefl _ _)
    · exact cover _ (pathOfEdge (mem_senders.mp he))
  refine ⟨Nat.le_trans (hn.length_le_of_subset sub) sz,?_⟩
  intro eq x ne hp
  apply Classical.byContradiction
  intro miss
  have nd' : (x :: i :: senders i es).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ne,mem_senders,miss],hn⟩
  have inc : x :: i :: senders i es ⊆ S := List.cons_subset.mpr ⟨cover x hp,sub⟩
  have bad := Nat.le_trans (nd'.length_le_of_subset inc) sz
  rw [List.length_cons,List.length_cons] at bad
  unfold Grouped.deg at eq
  omega

end RA
