import RestrictedAddition.PairDefs

namespace RA

/-- Two vertices lie in the same component if each reaches the other in
    the directed graph, without a chronological restriction. -/
def SameComponent (es : History) (x y : Nat) : Prop :=
  Back es y x ∧ Back es x y

theorem Back.trans {es : History} {x y z : Nat}
    (hzy : Back es z y) (hyx : Back es y x) : Back es z x := by
  induction hyx with
  | here => exact hzy
  | prev e _ ih => exact .prev e ih

/-- Find a vertex all of whose reachable vertices in V reach it back.
    When a vertex is prepended to V, select it if the previous choice
    reaches it. Transitivity preserves the required property. -/
private theorem terminal_vertex {V : List Nat} (es : History)
    (hd : V.Nodup) (hne : V ≠ []) :
    ∃ x ∈ V, ∀ y ∈ V, Back es y x → Back es x y := by
  induction V with
  | nil => contradiction
  | cons a V ih =>
    by_cases ht : V = []
    · subst V
      exact ⟨a,by simp,fun y hy _ => by simp at hy; subst y; exact .here⟩
    obtain ⟨x,hx,terminal⟩ := ih (List.nodup_cons.mp hd).2 ht
    by_cases ha : Back es a x
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro y hy h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact .here
      · exact ha.trans (terminal y hy' (h.trans ha))
    · refine ⟨x,List.mem_cons_of_mem a hx,?_⟩
      intro y hy h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (ha h).elim
      · exact terminal y hy' h

/-- Split off a nonempty final component. No edge goes from this block
    back into the remaining prefix. Reachability uses the full graph es. -/
theorem last_component {V : List Nat} (es : History) (hd : V.Nodup) (hne : V ≠ []) :
    ∃ R B : List Nat, (R++B).Perm V ∧ B ≠ [] ∧
      (∀ x ∈ B, ∀ y ∈ R, (x,y) ∉ es) ∧
      (∀ x ∈ B, ∀ y ∈ B, SameComponent es x y) := by
  classical
  obtain ⟨z,hz,terminal⟩ := terminal_vertex es hd hne
  let p := fun x => decide (Back es x z)
  let B := V.filter p
  let R := V.filter (fun x => !(p x))
  have hzB : z ∈ B := List.mem_filter.mpr ⟨hz,decide_eq_true Back.here⟩
  have reaches (x : Nat) (hx : x ∈ B) : SameComponent es z x := by
    obtain ⟨hm,h⟩ := List.mem_filter.mp hx
    have hz' := of_decide_eq_true h
    exact ⟨hz',terminal x hm hz'⟩
  refine ⟨R,B,List.perm_append_comm.trans (List.filter_append_perm p V),
    List.ne_nil_of_mem hzB,?_,?_⟩
  · intro x hx y hy e
    have h : Back es y z := (Back.prev e Back.here).trans (reaches x hx).1
    have hp : p y = true := decide_eq_true h
    have hq := (List.mem_filter.mp hy).2
    simp [hp] at hq
  · intro x hx y hy
    obtain ⟨zx,xz⟩ := reaches x hx
    obtain ⟨zy,yz⟩ := reaches y hy
    exact ⟨zy.trans xz,zx.trans yz⟩

end RA

