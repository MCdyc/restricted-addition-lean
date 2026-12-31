import RestrictedAddition.ApexTable0
import RestrictedAddition.ApexTable1
import RestrictedAddition.ApexTable2

namespace RA.Apex
open Side (Order)

set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

theorem layer_point (f : Order) (cd db : Bool) (ok : cd = true → db = false) (s : Mask) (k : Out) :
    count (parents f cd db s k) + newCost (layer f cd db (more f cd db s k)) k ≤
      count (layer f cd db s) := by
  have all : pointwise f cd db := by
    cases cd <;> cases db
    · exact points0 f
    · exact points2 f
    · exact points1 f
    · exact Bool.noConfusion (ok rfl)
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y k.a k.b k.c k.d

private def canEarly (f : Order) (cd : Bool) : Prop :=
  ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f cd false m).a → 4 ≤ count (ban f cd false m)) ∧
      ((layer f cd false m).b → 3 ≤ count (ban f cd false m)) ∧
      ((layer f cd false m).c → 1 ≤ count (ban f cd false m)) ∧
      ((layer f cd false m).d → 2 ≤ count (ban f cd false m))

theorem capEarly (f : Order) (cd : Bool) (s : Mask) :
    ((layer f cd false s).a → 4 ≤ count (ban f cd false s)) ∧
      ((layer f cd false s).b → 3 ≤ count (ban f cd false s)) ∧
      ((layer f cd false s).c → 1 ≤ count (ban f cd false s)) ∧
      ((layer f cd false s).d → 2 ≤ count (ban f cd false s)) := by
  have all : canEarly f cd  := by
    cases f <;> cases cd <;> unfold canEarly <;> decide +kernel
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

private def canLate (f : Order) : Prop :=
  ∀ p q r u s t v w x y : Bool,
    let m : Mask := ⟨p,q,r,u,s,t,v,w,x,y⟩
    ((layer f false true m).a → 4 ≤ count (ban f false true m)) ∧
      ((layer f false true m).b → 1 ≤ count (ban f false true m)) ∧
      ((layer f false true m).c → 2 ≤ count (ban f false true m)) ∧
      ((layer f false true m).d → 3 ≤ count (ban f false true m))

theorem capLate (f : Order) (s : Mask) :
    ((layer f false true s).a → 4 ≤ count (ban f false true s)) ∧
      ((layer f false true s).b → 1 ≤ count (ban f false true s)) ∧
      ((layer f false true s).c → 2 ≤ count (ban f false true s)) ∧
      ((layer f false true s).d → 3 ≤ count (ban f false true s)) := by
  have all : canLate f  := by
    cases f <;> unfold canLate <;> decide +kernel
  exact all s.p s.q s.r s.u s.s s.t s.v s.w s.x s.y

end RA.Apex
