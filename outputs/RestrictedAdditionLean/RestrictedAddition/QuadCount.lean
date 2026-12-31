import RestrictedAddition.CutExamples

namespace RA.Quad
open Pair Grouped

noncomputable def value (es : History) (L : List Nat) (a : Nat) (X : Pred) (i : Nat) :=
  min (Tri.bit (X i)) (Tri.bit (Knows es a i) - Tri.bit (Ext L es X i))

private theorem combine {a b c d e f g h j k l m n o p q x y z w : Int}
    (head : a+b+c+d ≤ j+k+l+m) (tail : e+f+g+h ≤ n+o+p+q)
    (hx : j+n ≤ x) (hy : k+o ≤ y) (hz : l+p ≤ z) (hw : m+q ≤ w) :
    (a+e)+(b+f)+(c+g)+(d+h) ≤ x+y+z+w := by omega

private noncomputable def total (es : History) (L M : List Nat) (v : Nat) (X : Pred) :=
  min (num M X : Int) ((num M (Knows es v) : Int) - num M (Ext L es X))

private theorem aggregate {es : History} {L M : List Nat} {a b c d : Nat}
    {X Y Z W : Pred}
    (pt : ∀ i ∈ L, Tri.bit (Parents es a i) + Tri.bit (Parents es b i) +
      Tri.bit (Parents es c i) + Tri.bit (Parents es d i) ≤
      value es L a X i + value es L b Y i + value es L c Z i + value es L d W i)
    (sub : M ⊆ L) :
    (num M (Parents es a) : Int) + num M (Parents es b) + num M (Parents es c) +
      num M (Parents es d) ≤
      total es L M a X + total es L M b Y + total es L M c Z + total es L M d W := by
  induction M with
  | nil => simp [total,num]
  | cons i M ih =>
    obtain ⟨hi,hs⟩ := List.cons_subset.mp sub
    rw [Tri.num_cons i M (Parents es a),Tri.num_cons i M (Parents es b),
      Tri.num_cons i M (Parents es c),Tri.num_cons i M (Parents es d)]
    exact combine (pt i hi) (ih hs)
      (Tri.count_min i X (Knows es a) (Ext L es X))
      (Tri.count_min i Y (Knows es b) (Ext L es Y))
      (Tri.count_min i Z (Knows es c) (Ext L es Z))
      (Tri.count_min i W (Knows es d) (Ext L es W))

private theorem layer {es : History} {L R : List Nat} {t v u : Nat}
    (w : Setup es L R t) (hv : v ∈ R) (cap : sends es R v ≤ u) (X : Pred) :
    (deg es v : Int) + total es L L v X ≤
      (num L (Parents es v) : Int) + Tri.slots es L X (t-u) + u := by
  classical
  have self : num R (Parents es v) + 1 ≤ num R (Knows es v) := by
    let P := R.filter fun i => decide (Parents es v i)
    have mem {x : Nat} : x ∈ P ↔ x ∈ R ∧ Parents es v x := by simp [P]
    have nd : R.Nodup := (List.nodup_append.mp w.nd).1
    have clean : (v::P).Nodup := List.nodup_cons.mpr
      ⟨fun h => (w.hi _ (mem.mp h).2).2.2 rfl,nd.filter _⟩
    apply clean.length_le_of_subset
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_filter.mpr ⟨hv,decide_eq_true (pathRefl _ _)⟩
    · obtain ⟨hr,p⟩ := mem.mp h
      exact List.mem_filter.mpr ⟨hr,decide_eq_true (pathOfEdge p)⟩
  have sent : num R (Parents es v) = sends es R v := by
    unfold num sends
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    by_cases e : (x,v) ∈ es <;> simp [Parents,e]
  have bound := Tri.known_count w hv
  rw [Tri.degree_count w v]
  unfold total Tri.slots
  omega

/-- The four layers reserve zero, one, two and three places respectively.
    Their total cost covers all ordinary and exceptional incoming edges. -/
theorem quad_count {es : History} {L : List Nat} {a b c d t : Nat}
    {X Y Z W : Pred} (w : Setup es L [a,b,c,d] t)
    (caps : sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
      sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 3)
    (pt : ∀ i ∈ L, Tri.bit (Parents es a i) + Tri.bit (Parents es b i) +
      Tri.bit (Parents es c i) + Tri.bit (Parents es d i) ≤
      value es L a X i + value es L b Y i + value es L c Z i + value es L d W i) :
    deg es a + deg es b + deg es c + deg es d ≤
      Tri.slots es L X t + Tri.slots es L Y (t-1) +
      Tri.slots es L Z (t-2) + Tri.slots es L W (t-3) + 6 := by
  have h := aggregate pt (List.Subset.refl L)
  obtain ⟨ca,cb,cc,cd⟩ := caps
  have ha := layer w (by simp) ca X
  have hb := layer w (by simp) cb Y
  have hc := layer w (by simp) cc Z
  have hd := layer w (by simp) cd W
  rw [Nat.sub_zero] at ha
  omega

end RA.Quad
