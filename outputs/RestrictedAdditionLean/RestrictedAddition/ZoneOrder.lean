import RestrictedAddition.ZoneEdges
import RestrictedAddition.Components

namespace RA.Grouped
open Classical

/-- Reverse the interaction edges so that a terminal component can be
placed at the beginning of the order. -/
noncomputable def links (es : History) (L R : List Nat) : History :=
  R.flatMap fun v =>
    (R.filter fun x => decide (Interacts es L x v)).map (fun x => (v,x))

theorem links_mem {es : History} {L R : List Nat} {v x : Nat} :
    (v,x) ∈ links es L R ↔ v ∈ R ∧ x ∈ R ∧ Interacts es L x v := by
  simp [links]

/-- A component of the interaction graph contains three distinct vertices. -/
def Tangled (es : History) (L R : List Nat) : Prop :=
  ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    SameComponent (links es L R) a b ∧ SameComponent (links es L R) a c

private theorem small_component {es : History} {L R B : List Nat}
    (no : ¬ Tangled es L R) (bd : B.Nodup) (ne : B ≠ []) (sub : B ⊆ R)
    (same : ∀ a ∈ B, ∀ b ∈ B, SameComponent (links es L R) a b) :
    B.length = 1 ∨ B.length = 2 := by
  match B with
  | [] => contradiction
  | [_] => exact .inl rfl
  | [_,_] => exact .inr rfl
  | a::b::c::T =>
    have ha : a ∈ a::b::c::T := by simp
    have hb : b ∈ a::b::c::T := by simp
    have hc : c ∈ a::b::c::T := by simp
    simp only [List.nodup_cons,List.mem_cons,not_or] at bd
    exact (no ⟨a,sub ha,b,sub hb,c,sub hc,bd.1.1,bd.1.2.1,bd.2.1.1,
      same a ha b hb,same a ha c hc⟩).elim

private theorem order_aux {es : History} {L R V : List Nat}
    (no : ¬ Tangled es L R) (sub : V ⊆ R) (vd : V.Nodup) :
    ∃ T : List Nat, T.Perm V ∧ Ordered es L T := by
  by_cases empty : V = []
  · subst V
    exact ⟨[],List.Perm.refl _,.nil⟩
  obtain ⟨F,B,perm,ne,closed,same⟩ := last_component (links es L R) vd empty
  have inc : F ++ B ⊆ R := perm.subset.trans sub
  obtain ⟨fi,bi⟩ := List.append_subset.mp inc
  obtain ⟨fd,bd,_⟩ := List.nodup_append.mp (perm.nodup_iff.mpr vd)
  have size := small_component no bd ne bi same
  have smaller : F.length < V.length := by
    have len := perm.length_eq
    rw [List.length_append] at len
    omega
  obtain ⟨T,pt,ordered⟩ := order_aux no fi fd
  refine ⟨B ++ T,(pt.append_left B).trans (List.perm_append_comm.trans perm),
    .step size ?_ ordered⟩
  intro x hx i hi he
  obtain ⟨v,hv,h⟩ := zone_of_send hi he
  have xf := pt.subset hx
  exact closed v hv x xf (links_mem.mpr ⟨bi hv,fi xf,h⟩)
termination_by V.length
decreasing_by exact smaller

/-- Singleton and two-vertex components of the interaction graph suffice
to order the exceptional rows, even if the original graph is strongly connected. -/
theorem zone_order {es : History} {L R : List Nat}
    (nd : R.Nodup) (no : ¬ Tangled es L R) :
    ∃ T : List Nat, T.Perm R ∧ Ordered es L T :=
  order_aux no (List.Subset.refl _) nd

end RA.Grouped
