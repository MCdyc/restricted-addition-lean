import RestrictedAddition.PairGraph
import RestrictedAddition.CrossBuild
import RestrictedAddition.CrossCert
import RestrictedAddition.CrossPay
import RestrictedAddition.CrossTable
import RestrictedAddition.DiagonalBuild
import RestrictedAddition.DiagonalCert
import RestrictedAddition.DiagonalPay
import RestrictedAddition.DiagonalTable
import RestrictedAddition.SlantBuild
import RestrictedAddition.SlantCert
import RestrictedAddition.SlantPay
import RestrictedAddition.SlantTable

namespace RA.Cross
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

private theorem caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 1 ∧ sends es [a,b,c,d] d ≤ 2 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ad,rev h.bc,rev h.cd,h.ac,h.ca,h.bd,h.db,
    h.ab,h.ad,h.bc,h.cd]

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    Quad.Scored es L [a,b,c,d] t := by
  refine ⟨a,b,c,d,.refl _,?_⟩
  obtain ⟨ca,cb,cc',cd⟩ := caps w ch
  by_cases ac : Points es L a c
  · by_cases bd : Points es L b d
    · have p := fun {x y : Nat} (e : (x,y) ∈ es) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) =>
        direct (Outer.loose w hx hy (w.hi _ e).2.2) e
      exact Quad.Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) w
        ⟨p ch.ab (by simp) (by simp),ac,p ch.ad (by simp) (by simp),
          p ch.bc (by simp) (by simp),bd,p ch.cd (by simp) (by simp)⟩ cl
    obtain ⟨f,z,P,Q,R,U,S,T,V,W,X,Y,aa,bb,no,cc,dd⟩ := Diagonal.build w cl ch ac bd
    obtain ⟨M,cert⟩ := Diagonal.assemble aa bb no cc dd
    exact Diagonal.pay w cert ⟨ca,cb,by omega,cd⟩ (Diagonal.layer f z)
      (Diagonal.layer_mono f z) (Diagonal.layer_cap f z) (Diagonal.layer_point f z)
  by_cases bd : Points es L b d
  · obtain ⟨f,g,h,z,P,Q,R,U,S,T,V,W,X,Y,aa,no,bb,cc,dd⟩ := Slant.build w cl ch ac bd
    obtain ⟨M,cert⟩ := Slant.assemble aa no bb cc dd
    exact Slant.pay w cert ⟨ca,by omega,cc',by omega⟩ (Slant.layer f g h z)
      (Slant.layer_mono f g h z) (Slant.layer_cap f g h z) (Slant.layer_point f g h z)
  obtain ⟨f,h,z,P,Q,R,S,T,V,W,U,X,Y,aa,noA,bb,noB,cc,dd⟩ := build w cl ch ac bd
  obtain ⟨M,cert⟩ := assemble aa noA bb noB cc dd
  exact pay w cert ⟨ca,by omega,cc',cd⟩ (layer f h)
    (layer_mono f h) (layer_cap f h) (layer_point f h)

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) d (by simp)).mpr sh.ad,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    (eq c (by simp) d (by simp)).mpr sh.cd,
    fun e => sh.ac ((eq a (by simp) c (by simp)).mp e),
    fun e => sh.ca ((eq c (by simp) a (by simp)).mp e),
    fun e => sh.bd ((eq b (by simp) d (by simp)).mp e),
    fun e => sh.db ((eq d (by simp) b (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Cross
