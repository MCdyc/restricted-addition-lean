import RestrictedAddition.PairDefs

namespace RA.Pair

def induced (es : History) (V : List Nat) : History :=
  es.filter (fun e => decide (e.1 ∈ V ∧ e.2 ∈ V))

private theorem start_in_block {es : History} {V : List Nat} {i x : Nat}
    (hi : i ∈ V) (hp : path x i (induced es V)) : x ∈ V := by
  induction es with
  | nil =>
    change x = i at hp
    exact hp.symm ▸ hi
  | cons e es ih =>
    by_cases h : e.1 ∈ V ∧ e.2 ∈ V
    · have g : path x i (e :: induced es V) := by simpa [induced, h] using hp
      rcases g with p | ⟨rfl, _⟩
      · exact ih p
      · exact h.1
    · apply ih
      simpa [induced, h] using hp

private theorem sender_partition {es : History} {V : List Nat} {i : Nat}
    (hi : i ∈ V) :
    (senders i es).length = (senders i (induced es V)).length +
      ((senders i es).filter (fun x => x ∉ V)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases eq : y = i
    · subst y
      by_cases h : x ∈ V <;> simp [induced, senders, h, hi] at ih ⊢ <;> omega
    · by_cases h : x ∈ V ∧ y ∈ V <;> simp [induced, senders, eq, h] at ih ⊢ <;> exact ih

/-- External direct senders lie in earlier blocks and still occupy
distinct slots in the original cover of each receiving row. -/
theorem project_block {n m : Nat} {es : History} {V R : List Nat}
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (hd : (R++V).Nodup) (sub : V ⊆ List.range n)
    (closed : ∀ x y, (x,y) ∈ es → y ∈ V → x ∈ R ++ V) :
    ∃ d : Nat → Nat, (∀ i ∈ V, d i ≤ R.length) ∧
      (∀ i ∈ V, (senders i es).length = (senders i (induced es V)).length + d i) ∧
      (∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i (induced es V) → x ∈ S) ∧
        S.length + d i ≤ m) ∧
      (∀ i ∈ V, (senders i es).length ≤ m-1) := by
  let D := fun i => (senders i es).filter (fun x => x ∉ V)
  have nd (i : Nat) : (D i).Nodup := (senders_nodup hf i).filter _
  refine ⟨fun i => (D i).length, ?_, fun _ h => sender_partition h, ?_, ?_⟩
  · intro i iv
    apply (nd i).length_le_of_subset
    intro x hx
    obtain ⟨e,h⟩ := List.mem_filter.mp hx
    exact (List.mem_append.mp (closed _ _ (mem_senders.mp e) iv)).resolve_right
      (of_decide_eq_true h)
  · intro i iv
    obtain ⟨T,cover,sz⟩ := hr i (List.mem_range.mp (sub iv))
    let S := V.filter (fun x => x ∈ T)
    have sl : (induced es V).Sublist es := List.filter_sublist
    refine ⟨S,fun x p => List.mem_filter.mpr ⟨start_in_block iv p,
      decide_eq_true (cover x (pathMono sl p))⟩,?_⟩
    have hn : (S ++ D i).Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_append.mp hd).2.1.filter _, nd i, ?_⟩
      intro x hx y hy eq
      subst y
      exact (of_decide_eq_true (List.mem_filter.mp hy).2) (List.mem_filter.mp hx).1
    have inc : S ++ D i ⊆ T := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact of_decide_eq_true (List.mem_filter.mp h).2
      · exact cover x (pathOfEdge (mem_senders.mp (List.mem_filter.mp h).1))
    simpa only [List.length_append] using Nat.le_trans (hn.length_le_of_subset inc) sz
  · intro i iv
    have := (sender_slots hi hf hr (List.mem_range.mp (sub iv))).1
    omega

end RA.Pair
