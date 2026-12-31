import RestrictedAddition.AllocationBound

namespace RA

/-- Realize prescribed numbers of incoming transfers from the disjoint list D.
Each target receives from the corresponding initial segment of D. -/
theorem cross_edges {D B : List Nat} {d : Nat → Nat}
    (nd : (D ++ B).Nodup) (ds : ∀ i ∈ B, d i ≤ D.length) :
    ∃ f : History, (∀ e ∈ f, e.1 ∈ D ∧ e.2 ∈ B) ∧ fresh f ∧
      ∀ i ∈ B, (senders i f).length = d i := by
  obtain ⟨hd,hb,sep⟩ := List.nodup_append.mp nd
  let f : History := B.flatMap fun i => (D.take (d i)).map fun x => (x,i)
  have mem {x i : Nat} : (x,i) ∈ f ↔ i ∈ B ∧ x ∈ D.take (d i) := by
    simp only [f,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨a,ha,y,hy,rfl,rfl⟩
      exact ⟨ha,hy⟩
    · rintro ⟨hi,hx⟩
      exact ⟨i,hi,x,hx,rfl,rfl⟩
  have ends : ∀ e ∈ f, e.1 ∈ D ∧ e.2 ∈ B := by
    rintro ⟨x,i⟩ he
    obtain ⟨hi,hx⟩ := mem.mp he
    exact ⟨List.take_subset _ _ hx,hi⟩
  have hf : fresh f := by
    apply List.Pairwise.imp_of_mem (R := (· ≠ ·))
    · intro e g he hg ne
      exact ⟨ne,fun eq => sep _ (ends _ he).1 _ (ends _ hg).2 (congrArg Prod.fst eq)⟩
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun ne eq => ne (congrArg Prod.fst eq)) ((List.take_sublist (d i) D).nodup hd))
    · refine List.Pairwise.imp ?_ hb
      intro i j ne e he g hg
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hg
      exact fun eq => ne (congrArg Prod.snd eq)
  refine ⟨f,ends,hf,?_⟩
  intro i hi
  have eq : ∀ x, x ∈ senders i f ↔ x ∈ D.take (d i) := by
    intro x
    rw [mem_senders,mem,and_iff_right hi]
  have len : (senders i f).length = (D.take (d i)).length :=
    Nat.le_antisymm
      ((senders_nodup hf i).length_le_of_subset (fun {x} h => (eq x).mp h))
      (((List.take_sublist (d i) D).nodup hd).length_le_of_subset (fun {x} h => (eq x).mpr h))
  rw [len,List.length_take,Nat.min_eq_left (ds i hi)]

end RA

