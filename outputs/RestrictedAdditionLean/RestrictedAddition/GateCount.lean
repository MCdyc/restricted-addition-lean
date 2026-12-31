import RestrictedAddition.GateDefs

namespace RA.Gate
open Pair Grouped

private theorem clip_layer {a e k x t u : Nat} (h : k+a ≤ t+1) :
    min (x : Int) ((a : Int) - e) ≤
      ((min x (t-u-e) : Nat) : Int) + ((u+1-k : Nat) : Int) := by
  omega

private theorem add_layers {j k l : Int} {a b c x y z r s t u v w : Nat}
    (total : (a : Int) + b + c ≤ j + k + l)
    (first : j ≤ (x : Int) + r) (second : k ≤ (y : Int) + s)
    (third : l ≤ (z : Int) + t) (cap : r+s+t+u+v+w ≤ 3) :
    (u+a)+(v+b)+(w+c) ≤ x+y+z+3 := by omega

/-- The three thresholds may differ. A shortage of known labels among
the three vertices is charged to the same budget as their direct edges. -/
theorem gate_count {es : History} {L : List Nat} {a b c t u v z : Nat}
    {X Y Z : Pred} (w : Setup es L [a,b,c] t)
    (capacity : (u+1 - num [a,b,c] (Knows es a)) +
      (v+1 - num [a,b,c] (Knows es b)) + (z+1 - num [a,b,c] (Knows es c)) +
      num [a,b,c] (Parents es a) + num [a,b,c] (Parents es b) +
      num [a,b,c] (Parents es c) ≤ 3)
    (p : ∀ i ∈ L, Tri.bit (Parents es a i) + Tri.bit (Parents es b i) +
        Tri.bit (Parents es c i) ≤
      min (Tri.bit (X i)) (Tri.bit (Knows es a i) - Tri.bit (Ext L es X i)) +
      min (Tri.bit (Y i)) (Tri.bit (Knows es b i) - Tri.bit (Ext L es Y i)) +
      min (Tri.bit (Z i)) (Tri.bit (Knows es c i) - Tri.bit (Ext L es Z i))) :
    deg es a + deg es b + deg es c ≤
      Tri.slots es L X (t-u) + Tri.slots es L Y (t-v) + Tri.slots es L Z (t-z) + 3 := by
  have total := Tour.aggregate p (List.Subset.refl L)
  rw [Tri.degree_count w a,Tri.degree_count w b,Tri.degree_count w c]
  unfold Tri.slots
  exact add_layers total
    (clip_layer (u:=u) (Tri.known_count w (v:=a) (by simp)))
    (clip_layer (u:=v) (Tri.known_count w (v:=b) (by simp)))
    (clip_layer (u:=z) (Tri.known_count w (v:=c) (by simp))) capacity

private theorem known_three (es : History) (a b c i : Nat) :
    num [a,b,c] (Knows es i) =
      (reaches a i es).toNat + (reaches b i es).toNat + (reaches c i es).toNat := by
  cases ha : reaches a i es <;> cases hb : reaches b i es <;>
    cases hc : reaches c i es <;> simp [num,Knows,← reaches_spec,ha,hb,hc]

private theorem parents_three (es : History) (a b c i : Nat) :
    num [a,b,c] (Parents es i) = edge es a i + edge es b i + edge es c i := by
  by_cases ha : (a,i) ∈ es <;> by_cases hb : (b,i) ∈ es <;>
    by_cases hc : (c,i) ∈ es <;> simp [num,Parents,edge,ha,hb,hc]

private theorem edge_bound (es : History) (x y : Nat) :
    edge es x y ≤ (reaches x y es).toNat ∧ edge es x y ≤ 1 := by
  by_cases h : (x,y) ∈ es
  · simp [edge,h,(reaches_spec x y es).mpr (pathOfEdge h)]
  · simp [edge,h]

/-- In the order a,b,c the three reverse edges are absent. Each
forward edge accounts for a known label at its destination. -/
theorem gate_capacity {es : History} {L : List Nat} {a b c t : Nat}
    (w : Setup es L [a,b,c] t) (ba : (b,a) ∉ es) (ca : (c,a) ∉ es)
    (cb : (c,b) ∉ es) :
    ((reaches b a es).toNat + (reaches c a es).toNat + 1 - num [a,b,c] (Knows es a)) +
    (1 + (reaches c b es).toNat + 1 - num [a,b,c] (Knows es b)) +
    (2 + 1 - num [a,b,c] (Knows es c)) + num [a,b,c] (Parents es a) +
    num [a,b,c] (Parents es b) + num [a,b,c] (Parents es c) ≤ 3 := by
  have self (i : Nat) : edge es i i = 0 :=
    ite_eq_right (fun h => (w.hi _ h).2.2 rfl)
  have refl (i : Nat) : (reaches i i es).toNat = 1 := by
    rw [(reaches_spec _ _ _).mpr (pathRefl _ _)]
    rfl
  have ab := edge_bound es a b
  have ac := edge_bound es a c
  have bc := edge_bound es b c
  simp only [known_three,parents_three,self,refl,
    show edge es b a = 0 from ite_eq_right ba,
    show edge es c a = 0 from ite_eq_right ca,
    show edge es c b = 0 from ite_eq_right cb]
  omega

end RA.Gate
