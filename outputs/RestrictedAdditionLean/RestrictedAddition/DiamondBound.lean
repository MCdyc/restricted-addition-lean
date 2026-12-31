import RestrictedAddition.PairGraph
import RestrictedAddition.DiamondBuild
import RestrictedAddition.DiamondCert
import RestrictedAddition.DiamondPay
import RestrictedAddition.DiamondTable

namespace RA.Diamond
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

private theorem caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 3 ∧ sends es [a,b,c,d] d ≤ 2 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.bd,rev h.cd,h.ad,h.da,h.bc,h.cb,
    h.ab,h.ac,h.bd,h.cd]

private theorem one (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (bc : Points es L b c) :
    Quad.Scored es L [a,b,c,d] t := by
  by_cases ad : Points es L a d
  · have p := fun {x y : Nat} (e : (x,y) ∈ es) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) =>
      direct (Outer.loose w hx hy (w.hi _ e).2.2) e
    exact Quad.Scored.of_order w cl ⟨a,b,c,d,.refl _,
      p ch.ab (by simp) (by simp),p ch.ac (by simp) (by simp),ad,bc,
      p ch.bd (by simp) (by simp),p ch.cd (by simp) (by simp)⟩
  obtain ⟨f,g,P,Q,R,U,S,T,V,W,X,Y,aa,bb,cc,dd,no⟩ := build w cl ch ad bc
  obtain ⟨M,cert⟩ := assemble aa bb cc dd no
  exact ⟨a,b,c,d,.refl _,pay w cert (caps w ch) (layer f g)
    (layer_mono f g) (layer_cap f g) (layer_point f g)⟩

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    Quad.Scored es L [a,b,c,d] t := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lcb := Outer.loose w (a:=c) (b:=b) (by simp) (by simp) (Ne.symm nd.2.1.1)
  rcases points_total lbc lcb with bc | cb
  · exact one w cl ch bc
  · have p : [a,c,b,d].Perm [a,b,c,d] := .cons _ (.swap _ _ _)
    exact Quad.Scored.perm p (one (setup_perm w p) (clear_perm p cl)
      ⟨ch.ac,ch.ab,ch.cd,ch.bd,ch.ad,ch.da,ch.cb,ch.bc⟩ cb)

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) c (by simp)).mpr sh.ac,
    (eq b (by simp) d (by simp)).mpr sh.bd,
    (eq c (by simp) d (by simp)).mpr sh.cd,
    fun e => sh.ad ((eq a (by simp) d (by simp)).mp e),
    fun e => sh.da ((eq d (by simp) a (by simp)).mp e),
    fun e => sh.bc ((eq b (by simp) c (by simp)).mp e),
    fun e => sh.cb ((eq c (by simp) b (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Diamond
