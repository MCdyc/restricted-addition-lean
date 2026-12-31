import RestrictedAddition.InnerBuild
import RestrictedAddition.InnerPay
import RestrictedAddition.InnerTable
import RestrictedAddition.InnerCert
import RestrictedAddition.OuterMiddle

namespace RA.Inner
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat}

theorem score (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Chain es a b c d) :
    deg es a + deg es b + deg es c + deg es d ≤
      (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lad := Outer.loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lbd := Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  by_cases pts : Points es L a c
  · exact Quad.Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) w
      ⟨direct lab ch.ab,pts,direct lad ch.ad,direct lbc ch.bc,direct lbd ch.bd,direct lcd ch.cd⟩ cl
  obtain ⟨f,g,h,z,P,Q,R,U,S,T,V,W,X,Y,aa,no,bb,cc,dd⟩ := build w cl ch pts
  obtain ⟨M,cert⟩ := assemble aa no bb cc dd
  exact pay w cert (chain_caps w ch) (layer f g h z) (layer_mono f g h z)
    (layer_cap f g h z) (layer_point f g h z)

end RA.Inner
