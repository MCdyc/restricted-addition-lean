import RestrictedAddition.FiveDefs

namespace RA.Five
open Gate Pair Grouped

/-- The hidden label from c already occupies one place at b. In the
late case b cannot send to c, so that row needs no extra allowance. -/
theorem capacity {es ab bc ca : History} {L : List Nat} {a b c t : Nat} {late : Bool}
    {P Q U W R : Pred} (r : Residue es L a b c t ab bc ca)
    (h : Cert es L a b c late P Q U W R) :
    (ka late+1 - num [a,b,c] (Knows es a)) +
    (2+1 - num [a,b,c] (Knows es b)) +
    (kc late+1 - num [a,b,c] (Knows es c)) +
    num [a,b,c] (Parents es a) + num [a,b,c] (Parents es b) +
    num [a,b,c] (Parents es c) ≤ 3 := by
  have self (x : Nat) : (x,x) ∉ es := fun e => (r.setup.hi _ e).2.2 rfl
  have pab : path a b es ↔ (a,b) ∈ es := ⟨r.onlyAB,pathOfEdge⟩
  have pbc : path b c es ↔ (b,c) ∈ es := ⟨r.onlyBC,pathOfEdge⟩
  have pca : path c a es ↔ (c,a) ∈ es := ⟨r.onlyCA,pathOfEdge⟩
  simp [num,List.filter_cons,Knows,Parents,pathRefl,self,r.first.rev,r.second.rev,r.third.rev,
    r.ba,r.ac,r.reverse.1,pab,pbc,pca]
  cases late with
  | false =>
    by_cases x : (a,b) ∈ es <;> by_cases y : (b,c) ∈ es <;>
      by_cases z : (c,a) ∈ es <;> simp [ka,kc,x,y,z]
  | true =>
    by_cases x : (a,b) ∈ es <;> by_cases z : (c,a) ∈ es <;> simp [ka,kc,x,h.bc rfl,z]

end RA.Five
