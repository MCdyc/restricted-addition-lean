import RestrictedAddition.TriDefs
import RestrictedAddition.TriBits

namespace RA.Tri
open Pair

theorem combine {a b c d e f l m n o p q x y z : Int}
    (h : a+b+c ≤ l+m+n) (t : d+e+f ≤ o+p+q)
    (hl : l+o ≤ x) (hm : m+p ≤ y) (hn : n+q ≤ z) :
    (a+d)+(b+e)+(c+f) ≤ x+y+z := by omega

theorem clipped {x y q u : Nat} (h : y ≤ q) :
    min (x : Int) ((y : Int) - u) ≤ (min x (q-u) : Nat) := by omega

theorem num_cons (i : Nat) (M : List Nat) (X : Pred) :
    (num (i::M) X : Int) = bit (X i) + (num M X : Int) := by
  classical
  unfold bit
  by_cases h : X i <;> simp [num,h,Int.add_comm]

theorem count_min {M : List Nat} (i : Nat) (X Y E : Pred) :
    min (bit (X i)) (bit (Y i) - bit (E i)) +
      min (num M X : Int) ((num M Y : Int) - num M E) ≤
      min (num (i::M) X : Int) ((num (i::M) Y : Int) - num (i::M) E) := by
  rw [num_cons,num_cons,num_cons]
  omega

private theorem count_all {es : History} {L M : List Nat} {a b c : Nat} {P Q U V W : Pred}
    (h : RA.Tri.Cut es L a b c P Q U V W) (sub : M ⊆ L) :
    (num M (Parents es a) : Int) + num M (Parents es b) + num M (Parents es c) ≤
      min (num M (J P U W) : Int)
        ((num M (Knows es c) : Int) - num M (Ext L es (J P U W))) +
      min (num M (K P U V W) : Int)
        ((num M (Knows es b) : Int) - num M (Ext L es (K P U V W))) +
      min (num M (RA.Tri.Z P Q U V W) : Int)
        ((num M (Knows es a) : Int) - num M (Ext L es (RA.Tri.Z P Q U V W))) := by
  induction M with
  | nil => simp [num]
  | cons i M ih =>
    obtain ⟨hi,hs⟩ := List.cons_subset.mp sub
    have head := bits h i hi
    have tail := ih hs
    have cj := count_min (M:=M) i (J P U W) (Knows es c) (Ext L es (J P U W))
    have bk := count_min (M:=M) i (K P U V W) (Knows es b) (Ext L es (K P U V W))
    have az := count_min (M:=M) i (RA.Tri.Z P Q U V W)
      (Knows es a) (Ext L es (RA.Tri.Z P Q U V W))
    rw [num_cons i M (Parents es a),num_cons i M (Parents es b),
      num_cons i M (Parents es c)]
    exact combine head tail cj bk az

/-- Summing the per-label inequalities reserves one of the ordinary
row slots at a and b, and two at c. -/
theorem tri_count {es : History} {L : List Nat} {a b c t : Nat} {P Q U V W : Pred}
    (h : RA.Tri.Cut es L a b c P Q U V W)
    (ha : num L (Knows es a) ≤ t-1) (hb : num L (Knows es b) ≤ t-1)
    (hc : num L (Knows es c) ≤ t-2) :
    num L (Parents es a) + num L (Parents es b) + num L (Parents es c) ≤
      cost es L P Q U V W t := by
  have all := count_all h (List.Subset.refl _)
  unfold cost slots
  rw [← Int.ofNat_le,Int.natCast_add,Int.natCast_add,Int.natCast_add,Int.natCast_add]
  exact Int.le_trans all (Int.add_le_add (Int.add_le_add (clipped hc) (clipped hb)) (clipped ha))

private theorem offset_clip {d r t k u y x : Nat} (s : k ≤ d + r) (h : y + k ≤ t) :
    min (x : Int) ((y : Int) - u) + k ≤ (min x (t - d - r - u) : Nat) + d + (r : Int) := by
  omega

private theorem offset_sum {l m n : Int} {a b c x y z da db dc d : Nat}
    (h : (a : Int) + b + c ≤ l + m + n)
    (ha : n + da ≤ (z : Int) + d + 1)
    (hb : m + db ≤ (y : Int) + d + 1)
    (hc : l + dc ≤ (x : Int) + d + 2) :
    a + b + c + da + db + dc ≤ x + y + z + 3*d + 4 := by omega

/-- Account for outside senders separately at each of the three targets. -/
theorem tri_offset {es : History} {L : List Nat} {a b c t d da db dc : Nat}
    {P Q U V W : Pred} (h : RA.Tri.Cut es L a b c P Q U V W)
    (sa : da ≤ d+1) (sb : db ≤ d+1) (sc : dc ≤ d+2)
    (ha : num L (Knows es a) + da ≤ t) (hb : num L (Knows es b) + db ≤ t)
    (hc : num L (Knows es c) + dc ≤ t) :
    num L (Parents es a) + num L (Parents es b) + num L (Parents es c) + da + db + dc ≤
      cost es L P Q U V W (t-d) + 3*d + 4 := by
  unfold cost slots
  exact offset_sum (count_all h (List.Subset.refl _))
    (offset_clip sa ha) (offset_clip sb hb) (offset_clip sc hc)

end RA.Tri
