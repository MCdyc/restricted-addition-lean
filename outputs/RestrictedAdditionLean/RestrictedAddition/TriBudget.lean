import RestrictedAddition.TriDefs

namespace RA.Tri
open Pair Grouped

theorem count_blocks {L R : List Nat} (P : Pred) :
    num (R ++ L) P = num R P + num L P := by
  simp [num,List.filter_append]

theorem known_count {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) {v : Nat} (hv : v ∈ R) :
    num R (Knows es v) + num L (Knows es v) ≤ t+1 := by
  classical
  obtain ⟨S,cover,sz⟩ := w.cap v (List.mem_append_left _ hv)
  let D := (R++L).filter (fun x => decide (Knows es v x))
  have nd : D.Nodup := w.nd.filter _
  have sub : D ⊆ S := fun _ hx => cover _ (of_decide_eq_true (List.mem_filter.mp hx).2)
  rw [← count_blocks]
  exact Nat.le_trans (nd.length_le_of_subset sub) sz

theorem degree_count {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) (v : Nat) :
    deg es v = num R (Parents es v) + num L (Parents es v) := by
  classical
  let D := (R++L).filter (fun x => decide (Parents es v x))
  have nd : D.Nodup := w.nd.filter _
  have both (x : Nat) : x ∈ D ↔ x ∈ senders v es := by
    simp only [D,List.mem_filter,decide_eq_true_eq,mem_senders]
    exact ⟨fun h => h.2,fun h => ⟨(w.hi _ h).1,h⟩⟩
  rw [← count_blocks]
  exact Nat.le_antisymm
    ((senders_nodup w.hf v).length_le_of_subset (fun x h => (both x).mpr h))
    (nd.length_le_of_subset (fun x h => (both x).mp h))

/-- The cycle gives each exceptional vertex one direct predecessor among
    the three. At c the extra path from a takes a second place. -/
theorem tri_budget {es : History} {L : List Nat} {a b c t : Nat}
    (w : Setup es L [a,b,c] t) (ab : (a,b) ∈ es) (bc : (b,c) ∈ es)
    (ca : (c,a) ∈ es) (ac : path a c es) :
    num L (Knows es a) ≤ t-1 ∧ num L (Knows es b) ≤ t-1 ∧
    num L (Knows es c) ≤ t-2 ∧
    deg es a + deg es b + deg es c =
      num L (Parents es a) + num L (Parents es b) + num L (Parents es c) + 3 := by
  have self (x : Nat) : (x,x) ∉ es := fun h => (w.hi _ h).2.2 rfl
  have ba := fresh_asymm w.hf (w.hi _ ab).2.2 ab
  have cb := fresh_asymm w.hf (w.hi _ bc).2.2 bc
  have nac := fresh_asymm w.hf (w.hi _ ca).2.2 ca
  refine ⟨?_,?_,?_,?_⟩
  · have ha := known_count w (v := a) (by simp)
    by_cases h : path b a es <;>
      simp [num,Knows,pathRefl,pathOfEdge ca,h] at ha ⊢ <;> omega
  · have hb := known_count w (v := b) (by simp)
    by_cases h : path c b es <;>
      simp [num,Knows,pathRefl,pathOfEdge ab,h] at hb ⊢ <;> omega
  · have hc := known_count w (v := c) (by simp)
    simp [num,Knows,pathRefl,pathOfEdge bc,ac] at hc ⊢
    omega
  · rw [degree_count w a,degree_count w b,degree_count w c]
    simp [num,Parents,ab,bc,ca,ba,cb,nac,self]
    omega

end RA.Tri

