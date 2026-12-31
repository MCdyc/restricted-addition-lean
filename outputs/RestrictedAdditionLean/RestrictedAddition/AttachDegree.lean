import RestrictedAddition.AllocationBound

namespace RA

private theorem attach_add (g f : History) (i : Nat) :
    Grouped.deg (g ++ f) i = Grouped.deg g i + Grouped.deg f i := by
  unfold Grouped.deg
  induction g with
  | nil => simp [senders]
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    by_cases h : y = i <;> simp [senders,h] <;> omega

private theorem attach_zero {g : History} {i : Nat} (h : ∀ e ∈ g, e.2 ≠ i) :
    Grouped.deg g i = 0 := by
  have hz : senders i g = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun x hx => h (x,i) (mem_senders.mp hx) rfl
  simp [Grouped.deg,hz]

/-- The two internal histories and the transfers from D to B have disjoint
    unordered pairs. Incoming transfers add only at their own targets. -/
theorem attach_structure {D B : List Nat} {g f q : History}
    (nd : (D++B).Nodup) (gi : inside B g)
    (fx : ∀ e ∈ f, e.1 ∈ D ∧ e.2 ∈ B) (qi : inside D q)
    (gf : fresh g) (ff : fresh f) (qf : fresh q) :
    inside (D++B) (g++f++q) ∧ fresh (g++f++q) ∧
    (∀ i ∈ B, Grouped.deg (g++f++q) i = Grouped.deg g i + Grouped.deg f i) ∧
    (∀ i ∈ D, Grouped.deg (g++f++q) i = Grouped.deg q i) := by
  have dis := (List.nodup_append.mp nd).2.2
  have left (e : Edge) (he : e ∈ g++f) : e.2 ∈ B := by
    rcases List.mem_append.mp he with h | h
    · exact (gi e h).2.1
    · exact (fx e h).2
  have both : fresh (g++f) := by
    refine List.pairwise_append.mpr ⟨gf,ff,?_⟩
    intro e he a ha
    obtain ⟨u,v,_⟩ := gi e he
    have x := (fx a ha).1
    exact ⟨fun eq => dis _ x _ u (congrArg Prod.fst eq).symm,
      fun eq => dis _ x _ v (congrArg Prod.snd eq).symm⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with hg | hf
      · obtain ⟨x,y,ne⟩ := gi e hg
        exact ⟨List.mem_append_right D x,List.mem_append_right D y,ne⟩
      · obtain ⟨x,y⟩ := fx e hf
        exact ⟨List.mem_append_left B x,List.mem_append_right D y,dis _ x _ y⟩
    · obtain ⟨x,y,ne⟩ := qi e h
      exact ⟨List.mem_append_left B x,List.mem_append_left B y,ne⟩
  · refine List.pairwise_append.mpr ⟨both,qf,?_⟩
    intro e he a ha
    have y := left e he
    obtain ⟨u,v,_⟩ := qi a ha
    exact ⟨fun eq => dis _ v _ y (congrArg Prod.snd eq).symm,
      fun eq => dis _ u _ y (congrArg Prod.snd eq).symm⟩
  · intro i hi
    have hz : Grouped.deg q i = 0 :=
      attach_zero (fun e he => dis _ (qi e he).2.1 _ hi)
    rw [attach_add,attach_add,hz,Nat.add_zero]
  · intro i hi
    have hz : Grouped.deg (g++f) i = 0 :=
      attach_zero (fun e he => (dis _ hi _ (left e he)).symm)
    rw [attach_add,hz,Nat.zero_add]

end RA

