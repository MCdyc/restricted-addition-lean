import RestrictedAddition.SpireCases
import RestrictedAddition.OverhangBuild
import RestrictedAddition.OverhangPay
import RestrictedAddition.OverhangCert
import RestrictedAddition.OverhangTable

namespace RA.Spire
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

theorem from_middle {m : Overhang.Mode} {g : Bool} {M : Nat → Overhang.Mask}
    (w : Setup es L [a,b,c,d] t) (ch : Shape es a b c d)
    (cert : Overhang.Certificate es L a b c d m g M) : Budget es L a b c d t := by
  obtain ⟨ca,cb,cc,cd⟩ := direct_caps w ch
  refine Overhang.pay w cert ?_ (Overhang.layer m g)
    (Overhang.layer_mono m g) (Overhang.layer_cap m g) (Overhang.layer_point m g)
  cases m <;> simp only [Overhang.caps] <;> omega

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) : Quad.Scored es L [a,b,c,d] t := by
  apply by_contacts w cl ch
  intro ad bd hit
  rcases Overhang.build w cl ch ad bd hit with
    ⟨e,g,P,Q,R,U,S,T,V,W,X,Y,J,r⟩ | ⟨g,P,Q,R,U,S,T,V,W,X,Y,J,K,r⟩
  · obtain ⟨M,cert⟩ := Overhang.assemble_front r
    exact from_middle w ch cert
  · obtain ⟨M,cert⟩ := Overhang.assemble_back r
    exact from_middle w ch cert

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) c (by simp)).mpr sh.ac,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    (eq c (by simp) d (by simp)).mpr sh.cd,
    fun e => sh.ad ((eq a (by simp) d (by simp)).mp e),
    fun e => sh.da ((eq d (by simp) a (by simp)).mp e),
    fun e => sh.bd ((eq b (by simp) d (by simp)).mp e),
    fun e => sh.db ((eq d (by simp) b (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Spire
