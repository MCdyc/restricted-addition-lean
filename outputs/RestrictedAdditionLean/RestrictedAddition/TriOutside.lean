import RestrictedAddition.TriBudget
import RestrictedAddition.AllocationLocal

namespace RA.Tri
open Pair Grouped

theorem outside_len (es : History) (D : List Nat) (i : Nat) :
    num D (Parents es i) ≤ D.length := by
  unfold num
  exact List.length_filter_le _ _

theorem perm_count {V R : List Nat} (p : V.Perm R) (P : Pred) :
    num R P = num V P := by
  classical
  exact (p.symm.filter (fun x => decide (P x))).length_eq

/-- The outside direct inputs and all known labels inside the triple count
    against the same row budget. -/
theorem outside_bound {es : History} {L R D U : List Nat} {t i : Nat}
    (w : Setup es L R t) (p : (D++U).Perm R) (hi : i ∈ U) :
    num L (Knows es i) + num D (Parents es i) + num U (Knows es i) ≤ t+1 := by
  classical
  have slots := known_count w (p.mem_iff.mp (List.mem_append_right D hi))
  rw [perm_count p,count_blocks] at slots
  have dn := (List.nodup_append.mp (p.symm.nodup (List.nodup_append.mp w.nd).1)).1
  let P := D.filter (fun x => decide (Parents es i x))
  let K := D.filter (fun x => decide (Knows es i x))
  have nd : P.Nodup := dn.filter _
  have sub : P ⊆ K := by
    intro x hx
    obtain ⟨hm,h⟩ := List.mem_filter.mp hx
    have hp := of_decide_eq_true h
    exact List.mem_filter.mpr ⟨hm,decide_eq_true (show Knows es i x from pathOfEdge hp)⟩
  have le : num D (Parents es i) ≤ num D (Knows es i) := nd.length_le_of_subset sub
  omega

/-- In a → b → c, the path from a to c occupies a slot even when the
    direct edge is absent. This saves one unit in the sum of the degrees. -/
theorem outside_budget {es : History} {L R D : List Nat} {a b c t : Nat}
    (w : Setup es L R t) (p : (D++[a,b,c]).Perm R)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : path a c es) (nac : (a,c) ∉ es) :
    ∃ da db dc : Nat, da ≤ D.length + 1 ∧ db ≤ D.length + 1 ∧ dc ≤ D.length + 2 ∧
      num L (Knows es a) + da ≤ t ∧ num L (Knows es b) + db ≤ t ∧
      num L (Knows es c) + dc ≤ t ∧
      deg es a + deg es b + deg es c + 1 ≤
        num L (Parents es a) + num L (Parents es b) + num L (Parents es c) + da+db+dc := by
  have self (x : Nat) : (x,x) ∉ es := fun h => (w.hi _ h).2.2 rfl
  have ba := fresh_asymm w.hf (w.hi _ ab).2.2 ab
  have cb := fresh_asymm w.hf (w.hi _ bc).2.2 bc
  refine ⟨num D (Parents es a) + edge es c a,
    num D (Parents es b) + 1,num D (Parents es c) + 2,?_,?_,?_,?_,?_,?_,?_⟩
  · have := outside_len es D a
    unfold edge
    split <;> omega
  · exact Nat.add_le_add_right (outside_len es D b) _
  · exact Nat.add_le_add_right (outside_len es D c) _
  · have ha := outside_bound w p (i := a) (by simp)
    have extra : 1 + edge es c a ≤ num [a,b,c] (Knows es a) := by
      by_cases ca : (c,a) ∈ es
      · by_cases h : path b a es <;> simp [num,Knows,pathRefl,pathOfEdge ca,h,edge,ca]
      · by_cases h : path b a es <;> by_cases g : path c a es <;>
          simp [num,Knows,pathRefl,h,g,edge,ca]
    omega
  · have hb := outside_bound w p (i := b) (by simp)
    have extra : 2 ≤ num [a,b,c] (Knows es b) := by
      by_cases h : path c b es <;> simp [num,Knows,pathRefl,pathOfEdge ab,h]
    omega
  · have hc := outside_bound w p (i := c) (by simp)
    have extra : num [a,b,c] (Knows es c) = 3 := by
      simp [num,Knows,pathRefl,pathOfEdge bc,ac]
    omega
  · rw [degree_count w a,degree_count w b,degree_count w c,
      perm_count p,perm_count p,perm_count p,count_blocks,count_blocks,count_blocks]
    by_cases ca : (c,a) ∈ es <;>
      simp [num,Parents,ab,bc,ca,ba,cb,nac,self,edge] <;> omega

end RA.Tri

