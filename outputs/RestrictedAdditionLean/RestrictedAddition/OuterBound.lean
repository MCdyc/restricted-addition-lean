import RestrictedAddition.OuterFirst
import RestrictedAddition.OuterLast
import RestrictedAddition.OuterMiddle
import RestrictedAddition.OuterCert
import RestrictedAddition.OuterTable
import RestrictedAddition.OuterPay

namespace RA.Outer
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat}

theorem score (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Chain es a b c d) :
    deg es a + deg es b + deg es c + deg es d ≤
      (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lac := loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1
  have lad := loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lbc := loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lbd := loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have lcd := loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  by_cases pts : Points es L a d
  · exact Quad.Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) w
      ⟨direct lab ch.ab,direct lac ch.ac,pts,direct lbc ch.bc,direct lbd ch.bd,direct lcd ch.cd⟩ cl
  obtain ⟨f,P,Q,R,aa,no,all⟩ := first lab lac lad ch cl
  obtain ⟨g,U,S,T,bb⟩ := two_out lbc lbd ch.bc ch.bd nd.2.2
    (no_back w cl (a:=b) (b:=c) (by simp) (by simp) ch.bc)
    (no_back w cl (a:=b) (b:=d) (by simp) (by simp) ch.bd)
  obtain ⟨V,W,cc⟩ := one_out lcd ch.cd
    (no_back w cl (a:=c) (b:=d) (by simp) (by simp) ch.cd)
  obtain ⟨X,Y,dd⟩ := last lad ch cl aa no all pts
  obtain ⟨M,cert⟩ := assemble aa bb cc dd no
  exact pay w cert (order_caps w ch) (layer f g) (layer_mono f g) (layer_cap f g) (layer_point f g)

end RA.Outer
