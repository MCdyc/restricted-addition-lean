import RestrictedAddition.WheelCharge
import RestrictedAddition.GateBound

namespace RA.Wheel
open Pair Grouped
open Tour (slot)

private def xBit (p q u v w r : Bool) := q || (p && (v || (u && (w || r))))
private def yBit (p u v w : Bool) := p || u || v || w
private def zBit (p u v w r : Bool) :=
  (p && u) || (u && v) || (p && w) || (u && w) || (v && w) || r

/-- For one regular label, upper bounds on the three direct transfers
    and on the possible layer memberships of its direct successors. -/
private def safe (p q u v w r x y z : Bool) : Prop :=
  let ep := x && (y || v)
  let eu := y && (z || w || r)
  let ew := z && (p || ep)
  let pa := (p && ep) || (q && x)
  let pb := (u && eu) || (v && y)
  let pc := (w && ew) || (r && z)
  (pa.toNat : Int) + pb.toNat + pc.toNat ≤
    slot (xBit p q u v w r) (xBit (p || ep) (q || x) (u || eu) (v || y) (w || ew) (r || z)) x +
    slot (yBit p u v w) (yBit (p || ep) (u || eu) (v || y) (w || ew)) y +
    slot (zBit p u v w r) (zBit (p || ep) (u || eu) (v || y) (w || ew) (r || z)) z

private instance (p q u v w r x y z : Bool) : Decidable (safe p q u v w r x y z) := by
  unfold safe
  exact inferInstance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ p q u v w r x y z : Bool, safe p q u v w r x y z := by
  decide +kernel

variable {es : History} {L : List Nat} {a b c i j t : Nat} {P Q U V W R : Pred}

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

theorem wheel_point (h : Wheel es L a b c P Q U V W R) (i : Nat) (hi : i ∈ L) :
    Tri.bit (Parents es a i) + Tri.bit (Parents es b i) + Tri.bit (Parents es c i) ≤
      min (Tri.bit (X P Q U V W R i)) (Tri.bit (Knows es a i) -
        Tri.bit (Ext L es (X P Q U V W R) i)) +
      min (Tri.bit (Y P Q U V W R i)) (Tri.bit (Knows es b i) -
        Tri.bit (Ext L es (Y P Q U V W R) i)) +
      min (Tri.bit (Z P Q U V W R i)) (Tri.bit (Knows es c i) -
        Tri.bit (Ext L es (Z P Q U V W R) i)) := by
  classical
  let p := decide (P i)
  let q := decide (Q i)
  let u := decide (U i)
  let v := decide (V i)
  let w := decide (W i)
  let r := decide (R i)
  let x := reaches i a es
  let y := reaches i b es
  let z := reaches i c es
  let ep := x && (y || v)
  let eu := y && (z || w || r)
  let ew := z && (p || ep)
  have pa : Parents es a i → ((p && ep) || (q && x)) := by
    simpa only [p,q,ep,x,y,v,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,reaches_spec]
      using h.pa i hi
  have pb : Parents es b i → ((u && eu) || (v && y)) := by
    simpa only [u,v,eu,y,z,w,r,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,reaches_spec,
      or_assoc] using h.pb i hi
  have pc : Parents es c i → ((w && ew) || (r && z)) := by
    simpa only [w,r,ew,p,ep,x,y,z,v,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,reaches_spec]
      using h.pc i hi
  have inc (j : Nat) (hj : j ∈ L) (e : (i,j) ∈ es) :
      (P j → (p || ep)) ∧ (Q j → (q || x)) ∧ (U j → (u || eu)) ∧
      (V j → (v || y)) ∧ (W j → (w || ew)) ∧ (R j → (r || z)) := by
    simpa only [ep,eu,ew,p,q,u,v,w,r,x,y,z,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,reaches_spec,or_assoc] using
      And.intro (supplied hj e (h.ep i hi)) (And.intro (supplied hj e (h.eq i hi))
        (And.intro (supplied hj e (h.eu i hi)) (And.intro (supplied hj e (h.ev i hi))
          (And.intro (supplied hj e (h.ew i hi)) (supplied hj e (h.er i hi))))))
  have test := table p q u v w r x y z
  unfold safe at test
  refine Int.le_trans (Int.add_le_add (Int.add_le_add (Gate.below pa) (Gate.below pb))
    (Gate.below pc)) (Int.le_trans test (Int.add_le_add (Int.add_le_add
      (pred_slot _ ?_ ?_) (pred_slot _ ?_ ?_)) (pred_slot _ ?_ ?_)))
  · simp [X,xBit,p,q,u,v,w,r]
  · intro j hj e
    have := inc j hj e
    simp only [X,xBit,Bool.and_eq_true,Bool.or_eq_true]
    simp only [Bool.or_eq_true] at this
    grind
  · simp [Y,yBit,p,u,v,w,or_assoc]
  · intro j hj e
    have := inc j hj e
    simp only [Y,yBit,Bool.or_eq_true]
    simp only [Bool.or_eq_true] at this
    grind
  · simp [Z,zBit,p,u,v,w,r,or_assoc]
  · intro j hj e
    have := inc j hj e
    simp only [Z,zBit,Bool.and_eq_true,Bool.or_eq_true]
    simp only [Bool.or_eq_true] at this
    grind

private theorem three_num {F : Pred} (a b c : Nat) [DecidablePred F] :
    num [a,b,c] F = (if F a then 1 else 0) + (if F b then 1 else 0) +
      (if F c then 1 else 0) := by
  by_cases x : F a <;> by_cases y : F b <;> by_cases z : F c <;>
    simp [num,x,y,z]

private theorem capacity (w : Setup es L [a,b,c] t) (ba : (b,a) ∉ es)
    (ca : (c,a) ∉ es) (cb : (c,b) ∉ es) (ac : (a,c) ∉ es) :
    (0+1 - num [a,b,c] (Knows es a)) + (2+1 - num [a,b,c] (Knows es b)) +
      (1+1 - num [a,b,c] (Knows es c)) + num [a,b,c] (Parents es a) +
      num [a,b,c] (Parents es b) + num [a,b,c] (Parents es c) ≤ 3 := by
  classical
  have self (i : Nat) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  rw [three_num,three_num,three_num,three_num,three_num,three_num]
  simp only [Knows,Parents,self,pathRefl,ba,ca,cb,ac,ite_true,ite_false]
  by_cases ab : (a,b) ∈ es <;> by_cases bc : (b,c) ∈ es
  · simp only [ab,bc,pathOfEdge ab,pathOfEdge bc,ite_true]; omega
  · simp only [ab,bc,pathOfEdge ab,ite_true,ite_false]; omega
  · simp only [ab,bc,pathOfEdge bc,ite_true,ite_false]; omega
  · simp only [ab,bc,ite_false]; omega

theorem wheel_count (w : Setup es L [a,b,c] t) (h : Wheel es L a b c P Q U V W R)
    (ba : (b,a) ∉ es) (ca : (c,a) ∉ es) (cb : (c,b) ∉ es) (ac : (a,c) ∉ es) :
    deg es a + deg es b + deg es c ≤ Tri.slots es L (X P Q U V W R) t +
      Tri.slots es L (Y P Q U V W R) (t-2) + Tri.slots es L (Z P Q U V W R) (t-1) + 3 :=
  Gate.gate_count (u:=0) (v:=2) (z:=1) w (capacity w ba ca cb ac) (wheel_point h)

theorem wheel_bound (w : Setup es L [a,b,c] t) (h : Wheel es L a b c P Q U V W R)
    (ba : (b,a) ∉ es) (ca : (c,a) ∉ es) (cb : (c,b) ∉ es) (ac : (a,c) ∉ es) :
    deg es a + deg es b + deg es c ≤ (L.map (room es [a,b,c] t)).sum + 3 :=
  Nat.le_trans (wheel_count w h ba ca cb ac) (Nat.add_le_add_right (wheel_charge w h) 3)

end RA.Wheel
