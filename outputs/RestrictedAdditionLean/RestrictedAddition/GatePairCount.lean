import RestrictedAddition.Covered

namespace RA.Gate
open Pair Grouped

/-- Neither member of this pair is a direct parent of the other.
The hidden path occupies one more place among the labels known to b. -/
theorem pair_count_hidden {es : History} {L : List Nat} {a b c t : Nat}
    {P Q U E D : Pred} (w : Setup es L [a,b,c] t) (cut : Cut es L a b P Q U E D)
    (hid : hidden es a b) :
    deg es a + deg es b ≤ Tri.slots es L (Y P U) (t-2) +
      Tri.slots es L (Z P Q U) (t-1) + 2 := by
  have self (x : Nat) : (x,x) ∉ es := fun h => (w.hi _ h).2.2 rfl
  have ca : num [a,b,c] (Parents es a) ≤ 1 ∧
      num [a,b,c] (Parents es a) + 1 ≤ num [a,b,c] (Knows es a) := by
    by_cases h : (c,a) ∈ es
    · by_cases k : path b a es <;>
        simp [num,Parents,Knows,self,cut.rev,pathRefl,h,pathOfEdge h,k]
    · by_cases k : path b a es <;> by_cases j : path c a es <;>
        simp [num,Parents,Knows,self,cut.rev,pathRefl,h,k,j]
  have cb : num [a,b,c] (Parents es b) ≤ 1 ∧
      num [a,b,c] (Parents es b) + 2 ≤ num [a,b,c] (Knows es b) := by
    by_cases h : (c,b) ∈ es
    · simp [num,Parents,Knows,self,hid.2,hid.1,pathRefl,h,pathOfEdge h]
    · by_cases k : path c b es <;>
        simp [num,Parents,Knows,self,hid.2,hid.1,pathRefl,h,k]
  have ha := Tri.known_count w (v:=a) (by simp)
  have hb := Tri.known_count w (v:=b) (by simp)
  have count := pair_count_slots cut (List.Subset.refl L)
  rw [Tri.degree_count w a,Tri.degree_count w b]
  unfold Tri.slots
  omega

end RA.Gate
