import RestrictedAddition.TourPoint
import RestrictedAddition.TriOutside

namespace RA.Tour
open Pair Grouped

theorem aggregate {es : History} {L M : List Nat} {a b c : Nat} {X Y Z : Pred}
    (p : ∀ i ∈ L, Tri.bit (Parents es a i) + Tri.bit (Parents es b i) +
        Tri.bit (Parents es c i) ≤
      min (Tri.bit (X i)) (Tri.bit (Knows es a i) - Tri.bit (Ext L es X i)) +
      min (Tri.bit (Y i)) (Tri.bit (Knows es b i) - Tri.bit (Ext L es Y i)) +
      min (Tri.bit (Z i)) (Tri.bit (Knows es c i) - Tri.bit (Ext L es Z i)))
    (sub : M ⊆ L) :
    (num M (Parents es a) : Int) + num M (Parents es b) + num M (Parents es c) ≤
      min (num M X : Int) ((num M (Knows es a) : Int) - num M (Ext L es X)) +
      min (num M Y : Int) ((num M (Knows es b) : Int) - num M (Ext L es Y)) +
      min (num M Z : Int) ((num M (Knows es c) : Int) - num M (Ext L es Z)) := by
  induction M with
  | nil => simp [num]
  | cons i M ih =>
    obtain ⟨hi,hs⟩ := List.cons_subset.mp sub
    rw [Tri.num_cons i M (Parents es a),Tri.num_cons i M (Parents es b),
      Tri.num_cons i M (Parents es c)]
    exact Tri.combine (p i hi) (ih hs) (Tri.count_min i X _ _)
      (Tri.count_min i Y _ _) (Tri.count_min i Z _ _)

private theorem budget {es : History} {L R D : List Nat} {a b c t : Nat}
    {m : Mode} {S : Nat → Mask} (w : Setup es L R t)
    (p : (D++[a,b,c]).Perm R)
    (h : Certificate es L a b c m S) (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    num L (Knows es a) + num D (Parents es a) + capA m ≤ t ∧
    num L (Knows es b) + num D (Parents es b) + capB m ≤ t ∧
    num L (Knows es c) + num D (Parents es c) + 2 ≤ t ∧
    deg es a + deg es b + deg es c =
      num L (Parents es a) + num L (Parents es b) + num L (Parents es c) +
      num D (Parents es a) + num D (Parents es b) + num D (Parents es c) + 3 := by
  have self (x : Nat) : (x,x) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have ba := fresh_asymm w.hf (w.hi _ ab).2.2 ab
  have cb := fresh_asymm w.hf (w.hi _ bc).2.2 bc
  have ca := fresh_asymm w.hf (w.hi _ ac).2.2 ac
  obtain ⟨hba,hca,hcb⟩ := h.facts
  refine ⟨?_,?_,?_,?_⟩
  · have ha := Tri.outside_bound w p (i:=a) (by simp)
    have ra := (reaches_spec a a es).mpr (pathRefl _ _)
    cases hb : reaches b a es <;> cases hc : reaches c a es <;>
      simp [num,Knows,ra,← reaches_spec,hb,hc,capA,hba,hca] at ha ⊢ <;> omega
  · have hb := Tri.outside_bound w p (i:=b) (by simp)
    have rb := (reaches_spec b b es).mpr (pathRefl _ _)
    have e := (reaches_spec _ _ _).mpr (pathOfEdge ab)
    cases hc : reaches c b es <;>
      simp [num,Knows,rb,← reaches_spec,e,hc,capB,hcb] at hb ⊢ <;> omega
  · have hc := Tri.outside_bound w p (i:=c) (by simp)
    simp [num,Knows,pathRefl,pathOfEdge bc,pathOfEdge ac] at hc ⊢
    omega
  · rw [Tri.degree_count w a,Tri.degree_count w b,Tri.degree_count w c,
      Tri.perm_count p,Tri.perm_count p,Tri.perm_count p,
      Tri.count_blocks,Tri.count_blocks,Tri.count_blocks]
    simp [num,Parents,ab,bc,ac,ba,cb,ca,self]
    omega

private theorem outside_clip {t d k r x y e : Nat} (sm : k ≤ d) (size : y+k+r ≤ t) :
    min (x : Int) ((y : Int) - e) + k ≤ (min x (t-d-r-e) : Nat) + (d : Int) := by omega

private theorem add_outside {l m n : Int} {a b c da db dc d x y z : Nat}
    (sum : (a : Int) + b + c ≤ l + m + n)
    (ha : l + da ≤ (x : Int) + d)
    (hb : m + db ≤ (y : Int) + d)
    (hc : n + dc ≤ (z : Int) + d) :
    a + b + c + da + db + dc + 3 ≤ x + y + z + 3*d + 3 := by omega

/-- The outside senders consume at most one slot per outside vertex
at each of the three targets. -/
theorem tour_outside {es : History} {L R D : List Nat} {a b c t : Nat}
    {m : Mode} {S : Nat → Mask} (w : Setup es L R t)
    (p : (D++[a,b,c]).Perm R)
    (h : Certificate es L a b c m S) (ok : ∀ s k, safe m s k)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    deg es a + deg es b + deg es c ≤
      Tri.slots es L (fun i => (layer m (S i)).x) (t-D.length-capA m) +
      Tri.slots es L (fun i => (layer m (S i)).y) (t-D.length-capB m) +
      Tri.slots es L (fun i => (layer m (S i)).z) (t-D.length-2) + 3*D.length + 3 := by
  obtain ⟨ha,hb,hc,eq⟩ := budget w p h ab bc ac
  have total := aggregate (X:=fun i => (layer m (S i)).x)
    (Y:=fun i => (layer m (S i)).y) (Z:=fun i => (layer m (S i)).z)
    (point h ok) (List.Subset.refl L)
  rw [eq]
  unfold Tri.slots
  exact add_outside total
    (outside_clip (Tri.outside_len es D a) ha)
    (outside_clip (Tri.outside_len es D b) hb)
    (outside_clip (Tri.outside_len es D c) hc)

/-- The three internal transfers are counted explicitly. The other
incoming edges are bounded by the capacities of the three layers. -/
theorem tour_count {es : History} {L : List Nat} {a b c t : Nat}
    {m : Mode} {S : Nat → Mask} (w : Setup es L [a,b,c] t)
    (h : Certificate es L a b c m S) (ok : ∀ s k, safe m s k)
    (ab : (a,b) ∈ es) (bc : (b,c) ∈ es) (ac : (a,c) ∈ es) :
    deg es a + deg es b + deg es c ≤
      Tri.slots es L (fun i => (layer m (S i)).x) (t-capA m) +
      Tri.slots es L (fun i => (layer m (S i)).y) (t-capB m) +
      Tri.slots es L (fun i => (layer m (S i)).z) (t-2) + 3 := by
  simpa using tour_outside (D:=[]) w (List.Perm.refl _) h ok ab bc ac

end RA.Tour
