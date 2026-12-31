import RestrictedAddition.UniformCheck
import RestrictedAddition.Components

namespace RA

/-- Three distinct exceptional rows in one strongly connected component. -/
def Triple (n : Nat) (es : History) : Prop :=
  ∃ a ∈ exceptions n es, ∃ b ∈ exceptions n es, ∃ c ∈ exceptions n es,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ SameComponent es a b ∧ SameComponent es a c

theorem triple_size {n : Nat} {es : History} (h : Triple n es) :
    3 ≤ (exceptions n es).length := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,_⟩ := h
  have nd : [a,b,c].Nodup := by simp [ab,ac,bc]
  have sub : [a,b,c] ⊆ exceptions n es := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  exact nd.length_le_of_subset sub

theorem first_three {L : List Nat} (nd : L.Nodup) (big : 3 ≤ L.length) :
    ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,L⟩⟩⟩
  · simp at big
  · simp at big
  · simp at big
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  exact ⟨a,by simp,b,by simp,c,by simp,nd.1.1,nd.1.2.1,nd.2.1.1⟩

/-- List the exceptional rows first, padding the first two positions with
    ordinary rows when there are fewer than two exceptions. -/
theorem split_few {n : Nat} {es : History} {B : List Nat}
    (hi : inside (List.range n) es) (nd : B.Nodup) (sub : B ⊆ List.range n)
    (few : ∀ T : List Nat, T.Nodup → T ⊆ B → T ⊆ exceptions n es → 3 ≤ T.length → False)
    (big : 2 ≤ B.length) :
    ∃ a b : Nat, ∃ W : List Nat, (a::b::W).Perm B ∧ CleanRows es W := by
  let p := fun y => !(regular n es y)
  let E := B.filter p
  let R := B.filter (fun i => !p i)
  have perm : (E ++ R).Perm B := List.filter_append_perm p B
  have clean : CleanRows es R := by
    intro x y hy ne path
    obtain ⟨hyb,hr⟩ := List.mem_filter.mp hy
    exact (regular_spec hi (List.mem_range.mp (sub hyb))).mp (by simpa [p] using hr) x ne path
  have except : E ⊆ exceptions n es := by
    intro x hx
    obtain ⟨hxb,hx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub hxb,hx⟩
  have inc : E ⊆ B := List.filter_sublist.subset
  have en : E.Nodup := nd.filter _
  have size := Nat.le_trans big (Nat.le_of_eq perm.length_eq.symm)
  clear_value E R
  cases E with
  | nil =>
    cases R with
    | nil => simp at size
    | cons a R =>
      cases R with
      | nil => simp at size
      | cons b W =>
        exact ⟨a,b,W,perm,fun x y hy => clean x y (by simp [hy])⟩
  | cons a E =>
    cases E with
    | nil =>
      cases R with
      | nil => simp at size
      | cons b W => exact ⟨a,b,W,perm,fun x y hy => clean x y (List.mem_cons_of_mem _ hy)⟩
    | cons b E =>
      cases E with
      | nil => exact ⟨a,b,R,perm,clean⟩
      | cons c E => exact (few _ en inc except (by simp)).elim

theorem split_component {n : Nat} {es : History} {B : List Nat}
    (hi : inside (List.range n) es) (nd : B.Nodup) (sub : B ⊆ List.range n)
    (h : ∀ x ∈ B, ∀ y ∈ B, SameComponent es x y) (no : ¬Triple n es)
    (big : 2 ≤ B.length) :
    ∃ a b : Nat, ∃ W : List Nat, (a::b::W).Perm B ∧ CleanRows es W := by
  refine split_few hi nd sub ?_ big
  intro T nt inc exc len
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := first_three nt len
  exact no ⟨a,exc ha,b,exc hb,c,exc hc,ab,ac,bc,
    h _ (inc ha) _ (inc hb),h _ (inc ha) _ (inc hc)⟩

end RA

