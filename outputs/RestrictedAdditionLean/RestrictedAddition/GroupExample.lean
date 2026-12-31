import RestrictedAddition.GroupOrder
import RestrictedAddition.LocalTriple

namespace RA.GroupExample

/-- The exceptional rows are 4, 5 and 6. The directed cycle
0 → 1 → 2 → 3 → 4 → 6 → 5 → 0 contains every vertex. -/
def ex : History :=
  [(1,3),(6,5),(0,1),(4,0),(2,3),(0,2),(6,0),(2,6),
   (1,2),(5,0),(1,5),(4,1),(4,6),(4,2),(3,4)]

theorem tight : ex.length = unitBound 7 4 ∧ ex.length = 15 := by
  decide +kernel

theorem exceptional_rows : exceptions 7 ex = [4,5,6] := by
  decide +kernel

private theorem component (i : Nat) (hi : i ∈ List.range 7) :
    SameComponent ex 0 i := by
  have e01 : Back ex 1 0 := .prev (by decide +kernel) .here
  have e12 : Back ex 2 1 := .prev (by decide +kernel) .here
  have e23 : Back ex 3 2 := .prev (by decide +kernel) .here
  have e34 : Back ex 4 3 := .prev (by decide +kernel) .here
  have e46 : Back ex 6 4 := .prev (by decide +kernel) .here
  have e65 : Back ex 5 6 := .prev (by decide +kernel) .here
  have e50 : Back ex 0 5 := .prev (by decide +kernel) .here
  have e02 := e12.trans e01
  have e03 := e23.trans e02
  have e04 := e34.trans e03
  have e06 := e46.trans e04
  have e60 := e50.trans e65
  have e40 := e60.trans e46
  have e30 := e40.trans e34
  have e20 := e30.trans e23
  change i ∈ [0,1,2,3,4,5,6] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.here,.here⟩
  · exact ⟨e01,e20.trans e12⟩
  · exact ⟨e02,e20⟩
  · exact ⟨e03,e30⟩
  · exact ⟨e04,e40⟩
  · exact ⟨e65.trans e06,e50⟩
  · exact ⟨e06,e60⟩

private theorem triple : InternalTriple 7 ex := by
  refine ⟨List.range 7,List.nodup_range,List.Subset.refl _,?_,by decide +kernel⟩
  intro i hi j hj
  obtain ⟨a,b⟩ := component i hi
  obtain ⟨c,d⟩ := component j hj
  exact ⟨c.trans b,a.trans d⟩

private theorem last_target {es u s : History} {p : Nat}
    (no : ∀ e ∈ es, e.2 ≠ 4) (eq : es ++ [(3,4)] = u ++ (p,4)::s) :
    p = 3 ∧ s = [] := by
  induction es generalizing u with
  | nil =>
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    have empty : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    simp at eq
    exact ⟨eq.1.symm,eq.2⟩
  | cons e es ih =>
    cases u with
    | nil =>
      have he : e = (p,4) := (List.cons.inj eq).1
      exact (no e List.mem_cons_self (congrArg Prod.snd he)).elim
    | cons f u =>
      exact ih (fun i hi => no i (List.mem_cons_of_mem _ hi)) (List.cons.inj eq).2

/-- The only input at 4 is the last operation, so its zone consists
of the sender 3 alone. -/
private theorem zone_four {i : Nat} (h : Grouped.zone ex [0,1,2,3] [4] i) : i = 3 := by
  obtain ⟨v,hv,l,s,p,eq,_,_,back⟩ := h
  have ev : v = 4 := List.mem_singleton.mp hv
  subst v
  let u : History := [(1,3),(0,1),(4,0),(2,3),(0,2),(1,2),(4,1),(4,2)]
  have projected : Pair.induced ex ([4] ++ [0,1,2,3]) = u ++ [(3,4)] := by
    unfold u
    decide +kernel
  rw [projected] at eq
  obtain ⟨rfl,rfl⟩ := last_target (es := u) (by unfold u; decide +kernel) eq
  change Back [] 3 i at back
  cases back with
  | here => rfl
  | prev e _ => contradiction

private theorem ordered : Grouped.Ordered ex [0,1,2,3] [4,5,6] := by
  refine .step (B := [4]) (F := [5,6]) (.inl rfl) ?_
    (.step (B := [5,6]) (F := []) (.inr rfl) (by simp) .nil)
  intro x hx i hi
  have h : i = 4 ∨ i = 3 :=
    hi.imp List.mem_singleton.mp (fun hz => zone_four hz.2)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> rcases h with rfl | rfl <;> decide +kernel

theorem verified :
    inside (List.range 7) ex ∧ fresh ex ∧ RowBound 7 4 ex ∧ InternalTriple 7 ex ∧
    ∃ R L : List Nat, (R++L).Perm (List.range 7) ∧ CleanRows ex L ∧
      Grouped.Ordered ex L R := by
  have hi : inside (List.range 7) ex := by unfold inside; decide +kernel
  refine ⟨hi,by unfold fresh; decide +kernel,(checkRows_spec hi).mp (by decide +kernel),
    triple,[4,5,6],[0,1,2,3],List.perm_append_comm,?_,ordered⟩
  intro x y hy ne p
  have ok : ∀ z ∈ [0,1,2,3], z < 7 ∧ regular 7 ex z = true := by decide +kernel
  obtain ⟨lt,reg⟩ := ok y hy
  exact (regular_spec hi lt).mp reg x ne p

end RA.GroupExample
