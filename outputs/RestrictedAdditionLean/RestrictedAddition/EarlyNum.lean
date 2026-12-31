import RestrictedAddition.EarlyDefs

namespace RA.Early
open Pair
variable {L : List Nat} {P Q : Pred} {x : Nat}

open Classical in
private theorem step (a : Nat) (T : List Nat) (F : Pred) :
    num (a::T) F = num T F + if F a then 1 else 0 := by
  by_cases h : F a <;> simp [num,h]

theorem nle (h : ∀ i ∈ L, P i → Q i) : num L P ≤ num L Q := by
  induction L with
  | nil => simp [num]
  | cons a T ih =>
    have tail := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have head := h a List.mem_cons_self
    simp only [step]
    grind

theorem nlt (h : ∀ i ∈ L, P i → Q i) (hx : x ∈ L) (qx : Q x) (px : ¬P x) :
    num L P < num L Q := by
  induction L with
  | nil => contradiction
  | cons a T ih =>
    have sub : ∀ i ∈ T, P i → Q i := fun i hi => h i (List.mem_cons_of_mem _ hi)
    have head := h a List.mem_cons_self
    simp only [step]
    rcases List.mem_cons.mp hx with rfl | mem
    · have tail := nle sub
      grind
    · have tail := ih sub mem
      grind

theorem nunion (L : List Nat) (P Q : Pred) :
    num L (fun i => P i ∨ Q i) ≤ num L P + num L Q := by
  induction L with
  | nil => simp [num]
  | cons a T ih =>
    simp only [step]
    grind

theorem nover (hx : x ∈ L) (px : P x) (qx : Q x) :
    num L (fun i => P i ∨ Q i) < num L P + num L Q := by
  induction L with
  | nil => contradiction
  | cons a T ih =>
    simp only [step]
    rcases List.mem_cons.mp hx with rfl | mem
    · have tail := nunion T P Q
      grind
    · have tail := ih mem
      grind

theorem nsplit (L : List Nat) (P Q : Pred) :
    num L P = num L (fun i => P i ∧ Q i) + num L (fun i => P i ∧ ¬Q i) := by
  induction L with
  | nil => simp [num]
  | cons a T ih =>
    simp only [step]
    grind

theorem earliest (hx : x ∈ L) (px : P x) :
    ∃ y ∈ L, P y ∧ ∀ i ∈ L, P i → rank L y ≤ rank L i := by
  suffices ∀ T : List Nat, (∃ y ∈ T, P y) →
      ∃ y ∈ T, P y ∧ ∀ i ∈ T, P i → rank L y ≤ rank L i from this L ⟨x,hx,px⟩
  intro T
  induction T with
  | nil => simp
  | cons a T ih =>
    intro mem
    by_cases has : ∃ y ∈ T, P y
    · obtain ⟨y,hy,py,m⟩ := ih has
      by_cases ha : P a ∧ rank L a ≤ rank L y
      · exact ⟨a,List.mem_cons_self,ha.1,by grind⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,py,by grind⟩
    · exact ⟨a,List.mem_cons_self,by grind,by grind⟩

end RA.Early
