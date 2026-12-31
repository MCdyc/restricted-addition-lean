import RestrictedAddition.PairGraph
import RestrictedAddition.ApexBuild
import RestrictedAddition.ApexCert
import RestrictedAddition.ApexPay
import RestrictedAddition.ApexTable

namespace RA.Apex
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

private theorem caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 1 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.ad,rev h.bc,h.bd,h.db,h.cd,h.dc,
    h.ab,h.ac,h.ad,h.bc]

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) : Quad.Scored es L [a,b,c,d] t := by
  obtain ⟨ca,cb,cc',cd'⟩ := caps w ch
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ab).2.2) ch.ab
  have ac := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ac).2.2) ch.ac
  have ad := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ad).2.2) ch.ad
  have bc := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.bc).2.2) ch.bc
  have tbd := points_total (Outer.loose w (a:=b) (b:=d) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  have tcd := points_total (Outer.loose w (a:=c) (b:=d) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  by_cases bd : Points es L b d
  · rcases tcd with cd | dc
    · exact Quad.Scored.of_order w cl ⟨a,b,c,d,(List.Perm.refl _),
      ⟨ab,ac,ad,bc,bd,cd⟩⟩
    · exact Quad.Scored.of_order w cl ⟨a,b,d,c,(((List.Perm.swap c d []).cons b).cons a),
      ⟨ab,ad,ac,bd,bc,dc⟩⟩
  by_cases dc : Points es L d c
  · have db := tbd.resolve_left bd
    exact Quad.Scored.of_order w cl ⟨a,d,b,c,(((List.Perm.swap b d [c]).cons a).trans (((List.Perm.swap c d []).cons b).cons a)),
      ⟨ad,ab,ac,db,dc,bc⟩⟩
  refine ⟨a,b,c,d,.refl _,?_⟩
  obtain ⟨f,cd,db,P,Q,R,U,S,T,V,W,X,Y,ok,aa,bb,no,cc,dd,ny⟩ := build w cl ch bd dc
  obtain ⟨M,cert⟩ := assemble aa bb no cc dd ny
  cases db
  · exact Early.pay w cert ⟨ca,cb,by omega,by omega⟩ (layer f cd false)
      (layer_mono f cd false) (capEarly f cd) (layer_point f cd false ok)
  have cdf : cd = false := by cases cd <;> grind
  subst cd
  exact Late.pay w cert ⟨ca,by omega,by omega,cd'⟩ (layer f false true)
    (layer_mono f false true) (capLate f) (layer_point f false true ok)

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) c (by simp)).mpr sh.ac,
    (eq a (by simp) d (by simp)).mpr sh.ad,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    fun e => sh.bd ((eq b (by simp) d (by simp)).mp e),
    fun e => sh.db ((eq d (by simp) b (by simp)).mp e),
    fun e => sh.cd ((eq c (by simp) d (by simp)).mp e),
    fun e => sh.dc ((eq d (by simp) c (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Apex
