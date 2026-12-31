import RestrictedAddition.SideFirst
import RestrictedAddition.SideMiddle
import RestrictedAddition.SideLast
import RestrictedAddition.OuterMiddle

namespace RA.Side
open Grouped Gate Pair

/-- Ten regions for the ordered chain with only the pair b,d missing. -/
theorem build {es : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Chain es a b c d) (rev : ¬Points es L b d) :
    ∃ (f : Order) (P Q R U S T V W X Y : Pred),
      Four es L a b c d f P Q R U ∧ Duo es L b c S T ∧ NoSend L es d T ∧
      Duo es L c d V W ∧ Last es L b c d S X Y := by
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have bc := Outer.loose w hb hc nd.2.1.1
  have bd := Outer.loose w hb hd nd.2.1.2
  have cd := Outer.loose w hc hd nd.2.2
  have cb := Outer.no_back w cl hb hc ch.bc
  have dc := Outer.no_back w cl hc hd ch.cd
  have nb : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have nd' : ¬path d b es := fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p)
  obtain ⟨f,P,Q,R,U,aa⟩ := first w cl ch
  obtain ⟨S,T,V,W,bb,no,cc,all⟩ := middle bc bd cd ch.bc ch.cd cb dc nd' nb
  obtain ⟨X,Y,dd⟩ := last bd ch.bd ch.db nb bb no all rev
  exact ⟨f,P,Q,R,U,S,T,V,W,X,Y,aa,bb,no,cc,dd⟩

end RA.Side
