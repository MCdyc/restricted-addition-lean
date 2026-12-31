import RestrictedAddition.Temporal

namespace RA

/-!
Every discarded edge gets one label other than the pivot. The charges on pivot
edges are unique by freshness. The other charges come from first receptions of
non-neighbors. Keeping the original neighbor test fixed through the recursion
is essential for the two sets of charges to stay disjoint.
-/

private theorem adj_tail {es : History} {e : Edge} {x v : Nat}
    (h : adj es x v) : adj (e :: es) x v := by
  exact h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private def available (v : Nat) (nb : Nat → Bool) (seen : List Nat)
    (es : History) (x : Nat) : Prop :=
  adj es x v ∨ (nb x = false ∧ x ∉ seen)

/-- Only recipients and direct senders to the pivot need be in the charge budget. -/
private def charge_budget (V : List Nat) (v : Nat) (es : History) : Prop :=
  ∀ e ∈ es, (e.2 = v → e.1 ∈ V) ∧ e.2 ∈ V ∧ e.1 ≠ e.2

private theorem new_charge {V : List Nat} {e : Edge} {es : History}
    {v : Nat} {nb : Nat → Bool} {seen : List Nat}
    (hi : charge_budget V v (e :: es)) (hf : fresh (e :: es))
    (hn : ∀ x, adj (e :: es) x v → nb x = true)
    (hd : e.1 = v ∨ e.2 = v ∨ (nb e.2 = false ∧ e.2 ∉ seen)) :
    ∃ x ∈ V, x ≠ v ∧ available v nb seen (e :: es) x ∧
      ¬ available v nb (e.2 :: seen) es x := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ha,hb,hab⟩ := hi _ List.mem_cons_self
  have hpair := (List.pairwise_cons.mp hf).1
  change a ≠ b at hab
  change a = v ∨ b = v ∨ (nb b = false ∧ b ∉ seen) at hd
  by_cases heq : a = v
  · subst a
    have he : adj ((v,b) :: es) b v := .inr List.mem_cons_self
    refine ⟨b,hb,Ne.symm hab,.inl he,?_⟩
    rintro ((hm | hm) | ⟨h0,_⟩)
    · exact (hpair _ hm).2 rfl
    · exact (hpair _ hm).1 rfl
    · simp [hn b he] at h0
  by_cases hbv : b = v
  · subst b
    have he : adj ((a,v) :: es) a v := .inl List.mem_cons_self
    refine ⟨a,ha rfl,hab,.inl he,?_⟩
    rintro ((hm | hm) | ⟨h0,_⟩)
    · exact (hpair _ hm).1 rfl
    · exact (hpair _ hm).2 rfl
    · simp [hn a he] at h0
  · obtain ⟨h,hu⟩ := (hd.resolve_left heq).resolve_left hbv
    refine ⟨b,hb,hbv,.inr ⟨h,hu⟩,?_⟩
    rintro (hprev | ⟨_,hseen⟩)
    · simp [hn b (adj_tail hprev)] at h
    · exact hseen List.mem_cons_self

private theorem charge_list {V : List Nat} {es : History}
    {v : Nat} {nb : Nat → Bool} {seen : List Nat}
    (hi : charge_budget V v es) (hf : fresh es)
    (hn : ∀ x, adj es x v → nb x = true) :
    ∃ xs : List Nat, xs.Nodup ∧
      es.length = (cut v nb seen es).length + xs.length ∧
      ∀ x ∈ xs, x ∈ V ∧ x ≠ v ∧ available v nb seen es x := by
  induction es generalizing seen with
  | nil => exact ⟨[], by simp, by simp [cut], by simp⟩
  | cons e es ih =>
    obtain ⟨xs, hnd, hlen, hmem⟩ := ih (seen := e.2 :: seen)
      (fun f hm => hi f (List.mem_cons_of_mem _ hm))
      (List.pairwise_cons.mp hf).2 (fun x hx => hn x (adj_tail hx))
    have lift : ∀ x ∈ xs, x ∈ V ∧ x ≠ v ∧ available v nb seen (e :: es) x := by
      intro x hx
      obtain ⟨hv,hne,ha⟩ := hmem x hx
      refine ⟨hv,hne,?_⟩
      rcases ha with h | ⟨h,hns⟩
      · exact .inl (adj_tail h)
      · exact .inr ⟨h, fun h0 => hns (List.mem_cons_of_mem _ h0)⟩
    simp only [cut, List.length_cons]
    split
    · next hd =>
        obtain ⟨x,hv,hne,ha,hnxt⟩ := new_charge hi hf hn hd
        have hnot : x ∉ xs := fun h => hnxt (hmem x h).2.2
        refine ⟨x :: xs, List.nodup_cons.mpr ⟨hnot,hnd⟩, ?_, ?_⟩
        · rw [List.length_cons, hlen, Nat.add_assoc]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | h
          · exact ⟨hv,hne,ha⟩
          · exact lift y h
    · exact ⟨xs,hnd,by rw [List.length_cons]; omega,lift⟩

theorem prune_charges {V : List Nat} {es : History} {v : Nat}
    (hi : ∀ e ∈ es, (e.2 = v → e.1 ∈ V) ∧ e.2 ∈ V ∧ e.1 ≠ e.2) (hf : fresh es) :
    es.length ≤ (prune v es).length + (V.erase v).length := by
  unfold prune
  let nb := fun x => es.contains (x,v) || es.contains (v,x)
  have hn : ∀ x, adj es x v → nb x = true := by
    intro x hx
    simpa [nb, List.contains_iff_mem, adj] using hx
  obtain ⟨xs, hnd, hlen, hmem⟩ := charge_list (seen := []) (v := v) (V := V) hi hf hn
  have hxs : xs ⊆ V.erase v := by
    intro x hx
    obtain ⟨h,hne,_⟩ := hmem x hx
    exact (List.mem_erase_of_ne hne).mpr h
  have hb := hnd.length_le_of_subset hxs
  rw [hlen]
  exact Nat.add_le_add_left hb _

theorem prune_count {V : List Nat} {es : History} {v : Nat}
    (hv : v ∈ V) (hi : inside V es) (hf : fresh es) :
    es.length ≤ (prune v es).length + (V.length - 1) := by
  rw [← List.length_erase_of_mem hv]
  exact prune_charges (fun e he => ⟨fun _ => (hi e he).1, (hi e he).2⟩) hf

theorem cut_structure (v : Nat) (nb : Nat → Bool) (seen : List Nat)
    (es : History) : (cut v nb seen es).Sublist es ∧
      ∀ e ∈ cut v nb seen es, e.1 ≠ v ∧ e.2 ≠ v := by
  induction es generalizing seen with
  | nil => simp [cut]
  | cons e es ih =>
    obtain ⟨hs,ha⟩ := ih (e.2 :: seen)
    simp only [cut]
    split
    · exact ⟨hs.cons e,ha⟩
    · next hk =>
        refine ⟨hs.cons_cons e,?_⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | ht
        · exact ⟨fun h => hk (.inl h), fun h => hk (.inr (.inl h))⟩
        · exact ha f ht

theorem prune_structure {V : List Nat} {es : History} (v : Nat)
    (hi : inside V es) (hf : fresh es) :
    inside (V.erase v) (prune v es) ∧ fresh (prune v es) := by
  obtain ⟨hs,ha⟩ := cut_structure v (fun x => es.contains (x,v) || es.contains (v,x)) [] es
  refine ⟨?_, List.Pairwise.sublist hs hf⟩
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := hi e (hs.subset he)
  obtain ⟨n₁,n₂⟩ := ha e he
  exact ⟨(List.mem_erase_of_ne n₁).mpr h₁, (List.mem_erase_of_ne n₂).mpr h₂, h₃⟩

end RA
