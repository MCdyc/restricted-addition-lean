import RestrictedAddition.SideBuild
import RestrictedAddition.SidePay
import RestrictedAddition.SideTable
import RestrictedAddition.SideCert
import RestrictedAddition.OuterMiddle

namespace RA.Side
open Pair Grouped Gate

variable {es : History} {L : List Nat} {a b c d t : Nat}

theorem score (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Chain es a b c d) :
    deg es a + deg es b + deg es c + deg es d ≤
      (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1
  have lac := Outer.loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1
  have lad := Outer.loose w (a:=a) (b:=d) (by simp) (by simp) nd.1.2.2
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  by_cases pts : Points es L b d
  · exact Quad.Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) w
      ⟨direct lab ch.ab,direct lac ch.ac,direct lad ch.ad,direct lbc ch.bc,pts,direct lcd ch.cd⟩ cl
  obtain ⟨f,P,Q,R,U,S,T,V,W,X,Y,aa,bb,no,cc,dd⟩ := build w cl ch pts
  obtain ⟨M,cert⟩ := assemble aa bb no cc dd
  exact pay w cert (order_caps w ch) (layer f) (layer_mono f)
    (layer_cap f) (layer_point f)

end RA.Side
