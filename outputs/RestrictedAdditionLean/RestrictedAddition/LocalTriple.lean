import RestrictedAddition.ComponentRows
import RestrictedAddition.PairProject

namespace RA

/-- Three exceptions remain after all edges external to the same
    strongly connected component have been removed. -/
def InternalTriple (n : Nat) (es : History) : Prop :=
  ∃ B : List Nat, B.Nodup ∧ B ⊆ List.range n ∧
    (∀ x ∈ B, ∀ y ∈ B, SameComponent es x y) ∧
    3 ≤ (exceptions n (Pair.induced es B)).length

private theorem ends_of_path {V : List Nat} {es : History} {x y : Nat}
    (hv : inside V es) (ne : x ≠ y) (p : path x y es) : x ∈ V ∧ y ∈ V := by
  induction es generalizing x with
  | nil => exact (ne p).elim
  | cons e es ih =>
    have ht : inside V es := fun f hf => hv f (List.mem_cons_of_mem _ hf)
    rcases p with h | ⟨rfl,h⟩
    · exact ih ht ne h
    · obtain ⟨hx,hz,_⟩ := hv e List.mem_cons_self
      refine ⟨hx,?_⟩
      by_cases he : e.2 = y
      · exact he ▸ hz
      · exact (ih ht he h).2

/-- An indirect-only label in a restricted history has both endpoints
    in B, so its missing direct edge is missing from the full history too. -/
theorem internal_exceptions {n y : Nat} {es : History} {B : List Nat}
    (hi : inside (List.range n) es) (hy : y ∈ exceptions n (Pair.induced es B)) :
    y ∈ B ∧ y ∈ exceptions n es := by
  have sl : (Pair.induced es B).Sublist es := List.filter_sublist
  have hsub : inside (List.range n) (Pair.induced es B) := fun e h => hi e (sl.subset h)
  have hb : inside B (Pair.induced es B) := by
    intro e h
    have hm := of_decide_eq_true (List.mem_filter.mp h).2
    exact ⟨hm.1,hm.2,(hsub _ h).2.2⟩
  obtain ⟨hr,hn⟩ := List.mem_filter.mp hy
  have bad : ¬ regular n (Pair.induced es B) y = true := by simpa using hn
  have rule := (regular_spec hsub (List.mem_range.mp hr)).mpr
  constructor
  · apply Classical.byContradiction
    intro h
    exact bad (rule (fun _ ne p => (h (ends_of_path hb ne p).2).elim))
  · refine List.mem_filter.mpr ⟨hr,?_⟩
    suffices ¬ regular n es y = true by simpa using this
    intro reg
    apply bad
    apply rule
    intro x ne p
    have he := (regular_spec hi (List.mem_range.mp hr)).mp reg x ne (pathMono sl p)
    exact List.mem_filter.mpr ⟨he,decide_eq_true (ends_of_path hb ne p)⟩

theorem internal_triple {n : Nat} {es : History}
    (hi : inside (List.range n) es) (h : InternalTriple n es) : Triple n es := by
  obtain ⟨B,_,_,same,big⟩ := h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := first_three (List.nodup_range.filter _) big
  obtain ⟨ha,ea⟩ := internal_exceptions hi ha
  obtain ⟨hb,eb⟩ := internal_exceptions hi hb
  obtain ⟨hc,ec⟩ := internal_exceptions hi hc
  exact ⟨a,ea,b,eb,c,ec,ab,ac,bc,same a ha b hb,same a ha c hc⟩

theorem split_internal {n : Nat} {es : History} {B : List Nat}
    (hi : inside (List.range n) es) (nd : B.Nodup) (sub : B ⊆ List.range n)
    (h : ∀ x ∈ B, ∀ y ∈ B, SameComponent es x y) (no : ¬InternalTriple n es)
    (big : 2 ≤ B.length) :
    ∃ a b : Nat, ∃ W : List Nat, (a::b::W).Perm B ∧ CleanRows (Pair.induced es B) W := by
  have sl : (Pair.induced es B).Sublist es := List.filter_sublist
  have hsub : inside (List.range n) (Pair.induced es B) := fun e he => hi e (sl.subset he)
  refine split_few hsub nd sub ?_ big
  intro T nt _ exc len
  exact no ⟨B,nd,sub,h,Nat.le_trans len (nt.length_le_of_subset exc)⟩

end RA

