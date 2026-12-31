import RestrictedAddition.FiveDefs

namespace RA.Five
open Pair Grouped
open Tour (slot)

private def xBit (late p q u w : Bool) :=
  if late then p || q || w else q || (u && (p || w))
private def yBit (late p q u w : Bool) :=
  if late then u || (p && (q || w)) else p || u || w
private def zBit (late p q u w r : Bool) :=
  if late then r || (q && w) || (p && u && w) else r || (p && w) || (q && u && w)

/-- For one ordinary label, count possible direct inputs and potential
    new layer memberships of its direct successors. -/
private def safe (late p q u w r x y z : Bool) : Prop :=
  let ep := x && (y || u)
  let ew := z && (if late then q || x else p || ep)
  let pa := (p && ep) || (q && x)
  let pb := u && y
  let pc := (w && ew) || (r && z)
  (pa.toNat : Int) + pb.toNat + pc.toNat ≤
    slot (xBit late p q u w) (xBit late (p || ep) (q || x) (u || y) (w || ew)) x +
    slot (yBit late p q u w) (yBit late (p || ep) (q || x) (u || y) (w || ew)) y +
    slot (zBit late p q u w r) (zBit late (p || ep) (q || x) (u || y) (w || ew) (r || z)) z

private instance (late p q u w r x y z : Bool) : Decidable (safe late p q u w r x y z) := by
  unfold safe
  exact inferInstance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ late p q u w r x y z : Bool, safe late p q u w r x y z := by
  decide +kernel

variable {es : History} {L : List Nat} {a b c i j : Nat} {late : Bool} {P Q U W R : Pred}

private theorem pred_slot (A : Pred) {x y : Bool} (here : A i ↔ x)
    (next : ∀ j ∈ L, (i,j) ∈ es → A j → y) :
    slot x y (reaches i a es) ≤
      min (Tri.bit (A i)) (Tri.bit (Knows es a i) - Tri.bit (Ext L es A i)) := by
  classical
  have eq : decide (A i) = x := by simp [here]
  have incl (j : Nat) (hj : j ∈ L) (e : (i,j) ∈ es) (h : decide (A j) = true) : y :=
    next j hj e (of_decide_eq_true h)
  have bound := Gate.bound_slot (a:=a) (fun j => decide (A j)) incl
  have ext : (fun j => decide (A j) = true) = A := by funext j; simp
  rw [eq,ext] at bound
  rw [propext here]
  exact bound

private theorem supplied {A : Pred} {F : Prop}
    (hj : j ∈ L) (e : (i,j) ∈ es) (ext : Ext L es A i → F) (h : A j) : A i ∨ F := by
  by_cases mem : A i
  · exact .inl mem
  · exact .inr (ext ⟨mem,j,hj,h,e⟩)

theorem point (h : Cert es L a b c late P Q U W R) :
    ∀ i ∈ L,
    Tri.bit (Parents es a i) + Tri.bit (Parents es b i) + Tri.bit (Parents es c i) ≤
      min (Tri.bit (X late P Q U W R i)) (Tri.bit (Knows es a i) -
        Tri.bit (Ext L es (X late P Q U W R) i)) +
      min (Tri.bit (Y late P Q U W R i)) (Tri.bit (Knows es b i) -
        Tri.bit (Ext L es (Y late P Q U W R) i)) +
      min (Tri.bit (Z late P Q U W R i)) (Tri.bit (Knows es c i) -
        Tri.bit (Ext L es (Z late P Q U W R) i)) := by
  intro i hi
  classical
  let p := decide (P i)
  let q := decide (Q i)
  let u := decide (U i)
  let w := decide (W i)
  let r := decide (R i)
  let x := reaches i a es
  let y := reaches i b es
  let z := reaches i c es
  let ep := x && (y || u)
  let ew := z && (if late then q || x else p || ep)
  have pa : Parents es a i → ((p && ep) || (q && x)) := by
    simpa only [p,q,ep,x,y,u,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,reaches_spec]
      using h.pa i hi
  have pb : Parents es b i → (u && y) := by
    simpa only [u,y,Bool.and_eq_true,decide_eq_true_eq,reaches_spec] using h.pb i hi
  have pc : Parents es c i → ((w && ew) || (r && z)) := by
    simpa only [Send,w,r,ew,q,p,ep,x,y,z,u,Bool.and_eq_true,Bool.or_eq_true,
      Bool.ite_eq_true_distrib,decide_eq_true_eq,reaches_spec] using h.pc i hi
  have inc (j : Nat) (hj : j ∈ L) (e : (i,j) ∈ es) :
      (P j → (p || ep)) ∧ (Q j → (q || x)) ∧ (U j → (u || y)) ∧
      (W j → (w || ew)) ∧ (R j → (r || z)) := by
    simpa only [Send,ep,ew,p,q,u,w,r,x,y,z,Bool.and_eq_true,Bool.or_eq_true,
      Bool.ite_eq_true_distrib,decide_eq_true_eq,reaches_spec] using
      And.intro (supplied hj e (h.ep i hi)) (And.intro (supplied hj e (h.eq i hi))
        (And.intro (supplied hj e (h.eu i hi))
          (And.intro (supplied hj e (h.ew i hi)) (supplied hj e (h.er i hi)))))
  have test := table late p q u w r x y z
  unfold safe at test
  refine Int.le_trans (Int.add_le_add (Int.add_le_add (Gate.below pa) (Gate.below pb))
    (Gate.below pc)) (Int.le_trans test (Int.add_le_add (Int.add_le_add
      (pred_slot _ ?_ ?_) (pred_slot _ ?_ ?_)) (pred_slot _ ?_ ?_)))
  · cases late <;> simp [X,xBit,p,q,u,w,or_assoc]
  · intro j hj e
    have := inc j hj e
    simp only [Bool.or_eq_true] at this
    simp only [X,xBit,Bool.ite_eq_true_distrib,Bool.and_eq_true,Bool.or_eq_true]
    grind
  · cases late <;> simp [Y,yBit,p,q,u,w,or_assoc]
  · intro j hj e
    have := inc j hj e
    simp only [Bool.or_eq_true] at this
    simp only [Y,yBit,Bool.ite_eq_true_distrib,Bool.and_eq_true,Bool.or_eq_true]
    grind
  · cases late <;> simp [Z,zBit,p,q,u,w,r,or_assoc,and_assoc]
  · intro j hj e
    have := inc j hj e
    simp only [Bool.or_eq_true] at this
    simp only [Z,zBit,Bool.ite_eq_true_distrib,Bool.and_eq_true,Bool.or_eq_true]
    grind

end RA.Five
