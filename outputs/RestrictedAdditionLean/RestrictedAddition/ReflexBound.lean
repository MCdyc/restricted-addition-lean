import RestrictedAddition.PairGraph
import RestrictedAddition.ReflexBuild
import RestrictedAddition.ReflexCert
import RestrictedAddition.ReflexPay
import RestrictedAddition.ReflexTable
import RestrictedAddition.MirrorBuild
import RestrictedAddition.MirrorCert
import RestrictedAddition.MirrorPay
import RestrictedAddition.MirrorTable

namespace RA.Reflex
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

private theorem caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 2 ∧
    sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 0 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.bc,rev h.db,h.ad,h.da,h.cd,h.dc,
    h.ab,h.ac,h.bc,h.db]

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) : Quad.Scored es L [a,b,c,d] t := by
  obtain ⟨ca,cb,cc',cd'⟩ := caps w ch
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ab).2.2) ch.ab
  have ac := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ac).2.2) ch.ac
  have bc := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.bc).2.2) ch.bc
  have db := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.db).2.2) ch.db
  have tad := points_total (Outer.loose w (a:=a) (b:=d) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  by_cases dc : Points es L d c
  · rcases tad with ad | da
    · exact Quad.Scored.of_order w cl ⟨a,d,b,c,(((List.Perm.swap b d [c]).cons a).trans (((List.Perm.swap c d []).cons b).cons a)),
      ⟨ad,ab,ac,db,dc,bc⟩⟩
    · exact Quad.Scored.of_order w cl ⟨d,a,b,c,((List.Perm.swap a d [b,c]).trans (((List.Perm.swap b d [c]).cons a).trans (((List.Perm.swap c d []).cons b).cons a))),
      ⟨da,db,dc,ab,ac,bc⟩⟩
  refine ⟨a,b,c,d,.refl _,?_⟩
  by_cases ad : Points es L a d
  · obtain ⟨f,z,P,Q,R,U,S,T,V,W,X,Y,aa,bb,cc,dd,no⟩ := Mirror.build w cl ch ad dc
    obtain ⟨M,cert⟩ := Mirror.assemble aa bb cc dd no
    exact Mirror.pay w cert ⟨ca,by omega,cc',by omega⟩ (Mirror.layer f z)
      (Mirror.layer_mono f z) (Mirror.layer_cap f z) (Mirror.layer_point f z)
  obtain ⟨f,h,j,P,Q,R,U,S,T,V,W,X,Y,aa,bb,cc,dd⟩ := build w cl ch ad dc
  obtain ⟨M,cert⟩ := assemble aa bb cc dd
  exact pay w cert ⟨by omega,by omega,cc',cd'⟩ (layer f h j)
    (layer_mono f h j) (layer_cap f h j) (layer_point f h j)

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) c (by simp)).mpr sh.ac,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    (eq d (by simp) b (by simp)).mpr sh.db,
    fun e => sh.ad ((eq a (by simp) d (by simp)).mp e),
    fun e => sh.da ((eq d (by simp) a (by simp)).mp e),
    fun e => sh.cd ((eq c (by simp) d (by simp)).mp e),
    fun e => sh.dc ((eq d (by simp) c (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Reflex
