import RestrictedAddition.PairGraph
import RestrictedAddition.BasinBuild
import RestrictedAddition.BasinCert
import RestrictedAddition.BasinPay
import RestrictedAddition.BasinTable

namespace RA.Basin
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

private theorem direct_caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 3 ∧ sends es [a,b,c,d] b ≤ 0 ∧
    sends es [a,b,c,d] c ≤ 1 ∧ sends es [a,b,c,d] d ≤ 0 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ba,rev h.ca,rev h.da,rev h.bc,h.bd,h.db,h.cd,h.dc,
    h.ba,h.ca,h.da,h.bc]

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) : Quad.Scored es L [a,b,c,d] t := by
  obtain ⟨ca',cb,cc',cd'⟩ := direct_caps w ch
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ba := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ba).2.2) ch.ba
  have ca := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ca).2.2) ch.ca
  have da := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.da).2.2) ch.da
  have bc := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.bc).2.2) ch.bc
  have tbd := points_total (Outer.loose w (a:=b) (b:=d) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  have tcd := points_total (Outer.loose w (a:=c) (b:=d) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  by_cases bd : Points es L b d
  · rcases tcd with cd | dc
    · exact Quad.Scored.of_order w cl ⟨b,c,d,a,((((List.Perm.swap a d []).cons c).cons b).trans (((List.Perm.swap a c [d]).cons b).trans (List.Perm.swap a b [c,d]))),
      ⟨bc,bd,ba,cd,ca,da⟩⟩
    · exact Quad.Scored.of_order w cl ⟨b,d,c,a,(((List.Perm.swap c d [a]).cons b).trans ((((List.Perm.swap a d []).cons c).cons b).trans (((List.Perm.swap a c [d]).cons b).trans (List.Perm.swap a b [c,d])))),
      ⟨bd,bc,ba,dc,da,ca⟩⟩
  by_cases dc : Points es L d c
  · have db := tbd.resolve_left bd
    exact Quad.Scored.of_order w cl ⟨d,b,c,a,((List.Perm.swap b d [c,a]).trans (((List.Perm.swap c d [a]).cons b).trans ((((List.Perm.swap a d []).cons c).cons b).trans (((List.Perm.swap a c [d]).cons b).trans (List.Perm.swap a b [c,d]))))),
      ⟨db,dc,da,bc,ba,ca⟩⟩
  refine ⟨a,b,c,d,.refl _,?_⟩
  obtain ⟨f,g,h,cd,db,P,Q,R,U,S,T,V,W,X,Y,aa,bb,cc,dd,ed,lc⟩ := build w cl ch bd dc
  obtain ⟨M,cert⟩ := assemble aa bb cc dd ed (fun he => (lc he).1)
  have ok := fun he => (lc he).2
  have cp := layer_cap f g h cd db
  cases eq : early f db
  · simp only [eq, Bool.false_eq_true, ↓reduceIte] at cp
    exact Late.pay w cert ⟨ca',by omega,cc',cd'⟩ (layer f g h cd db)
      (layer_mono f g h cd db) cp (layer_point f g h cd db ok)
  simp only [eq, ↓reduceIte] at cp
  exact Early.pay w cert ⟨ca',cb,by omega,by omega⟩ (layer f g h cd db)
    (layer_mono f g h cd db) cp (layer_point f g h cd db ok)

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq b (by simp) a (by simp)).mpr sh.ba,
    (eq c (by simp) a (by simp)).mpr sh.ca,
    (eq d (by simp) a (by simp)).mpr sh.da,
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

end RA.Basin
