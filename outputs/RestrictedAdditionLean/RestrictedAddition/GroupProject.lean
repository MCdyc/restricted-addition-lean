import RestrictedAddition.GroupDefs

namespace RA.Grouped

theorem source_mem {es : History} {V : List Nat} {x i : Nat}
    (hi : inside V es) (iv : i ∈ V) (hp : path x i es) : x ∈ V := by
  induction es with
  | nil => exact (show x = i from hp).symm ▸ iv
  | cons e es ih =>
    rcases hp with hp | ⟨rfl,_⟩
    · exact ih (fun f hf => hi f (List.mem_cons_of_mem _ hf)) hp
    · exact (hi e List.mem_cons_self).1

private theorem kept_senders {es : History} {V : List Nat} {i : Nat}
    (iv : i ∈ V) :
    senders i (Pair.induced es V) =
      (senders i es).filter (fun j => decide (j ∈ V)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases eq : y = i
    · subst y
      by_cases h : x ∈ V <;> simp [Pair.induced,senders,iv,h] at ih ⊢ <;> exact ih
    · by_cases h : x ∈ V ∧ y ∈ V <;>
        simp [Pair.induced,senders,eq,h] at ih ⊢ <;> exact ih

/-- Project to B and the ordinary labels. Every discarded direct sender
    still occupies a distinct place in the original cover. -/
theorem project {es : History} {L R A B F : List Nat} {t h : Nat}
    (w : Setup es L R t) (p : (A++B++F).Perm R) (fit : Fits es L B F A.length h) :
    ∃ d : Nat → Nat, (∀ v ∈ B, d v ≤ h) ∧
      (∀ v ∈ B, deg es v = deg (Pair.induced es (B++L)) v + d v) ∧
      (∀ i ∈ B++L, ∃ S : List Nat, (∀ x, path x i (Pair.induced es (B++L)) → x ∈ S) ∧
        S.length + d i ≤ t+1) ∧
      (∀ i ∈ L, ordinary (Pair.induced es (B++L)) L i = ordinary es L i) ∧
      CleanRows (Pair.induced es (B++L)) L ∧
      inside (B++L) (Pair.induced es (B++L)) := by
  let V := B++L
  let D (i : Nat) := (senders i es).filter (fun x => !(decide (x ∈ V)))
  have nd (i : Nat) : (D i).Nodup := (senders_nodup w.hf i).filter _
  have outside {i x : Nat} (hx : x ∈ D i) : x ∉ V := by
    have h := (List.mem_filter.mp hx).2
    simpa using h
  have sl : (Pair.induced es V).Sublist es := List.filter_sublist
  have sub : V.Sublist (A++B++F++L) :=
    ((List.sublist_append_right A B).trans (List.sublist_append_left _ F)).append_right L
  have perm := p.append_right L
  have vn : V.Nodup := sub.nodup (perm.symm.nodup w.nd)
  have ins : inside V (Pair.induced es V) := by
    intro e he
    obtain ⟨he',h⟩ := List.mem_filter.mp he
    obtain ⟨hx,hy⟩ := of_decide_eq_true h
    exact ⟨hx,hy,(w.hi _ he').2.2⟩
  refine ⟨fun i => (D i).length,?_,?_,?_,?_,?_,ins⟩
  · intro v hv
    have inc : D v ⊆ A ++ F.filter (fun j => decide ((j,v) ∈ es)) := by
      intro x hx
      have e := mem_senders.mp (List.mem_filter.mp hx).1
      have hx' := perm.mem_iff.mpr (w.hi _ e).1
      have out := outside hx
      simp only [List.mem_append] at hx'
      rcases hx' with ((ha | hb) | hf) | hl
      · exact List.mem_append.mpr (.inl ha)
      · exact (out (List.mem_append.mpr (.inl hb))).elim
      · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hf,decide_eq_true e⟩))
      · exact (out (List.mem_append.mpr (.inr hl))).elim
    have bound := (nd v).length_le_of_subset inc
    rw [List.length_append] at bound
    exact Nat.le_trans bound (fit.1 v hv)
  · intro v hv
    have hV : v ∈ V := List.mem_append.mpr (.inl hv)
    have hp := (List.filter_append_perm (fun x => decide (x ∈ V)) (senders v es)).length_eq
    rw [List.length_append,← kept_senders hV] at hp
    exact hp.symm
  · intro i hi
    obtain ⟨T,cover,sz⟩ := w.cap i (perm.mem_iff.mp (sub.subset hi))
    let S := V.filter (fun x => decide (x ∈ T))
    refine ⟨S,fun x hp => List.mem_filter.mpr ⟨source_mem ins hi hp,
      decide_eq_true (cover x (pathMono sl hp))⟩,?_⟩
    have hn : (S ++ D i).Nodup := by
      refine List.nodup_append.mpr ⟨vn.filter _,nd i,?_⟩
      intro x hx y hy eq
      subst y
      exact outside hy (List.mem_filter.mp hx).1
    have inc : S ++ D i ⊆ T := by
      intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact of_decide_eq_true (List.mem_filter.mp hx').2
      · exact cover x (pathOfEdge (mem_senders.mp (List.mem_filter.mp hx').1))
    simpa only [List.length_append] using Nat.le_trans (hn.length_le_of_subset inc) sz
  · intro i hi
    unfold ordinary
    rw [kept_senders (List.mem_append_right B hi),List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    by_cases h : x ∈ L <;> simp [h]
  · intro x y hy ne hp
    have yv := List.mem_append_right B hy
    have xv := source_mem ins yv hp
    exact List.mem_filter.mpr
      ⟨w.hc x y hy ne (pathMono sl hp),decide_eq_true ⟨xv,yv⟩⟩

end RA.Grouped

