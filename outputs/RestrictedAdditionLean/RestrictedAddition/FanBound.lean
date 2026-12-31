import RestrictedAddition.PairGraph
import RestrictedAddition.FanTurn
import RestrictedAddition.FanBack
import RestrictedAddition.RelayBuild
import RestrictedAddition.RelayCert
import RestrictedAddition.RelayPay
import RestrictedAddition.RelayTable
import RestrictedAddition.BendCert
import RestrictedAddition.BendPay
import RestrictedAddition.BendTable
import RestrictedAddition.TurnCert
import RestrictedAddition.TurnPay
import RestrictedAddition.TurnTable

namespace RA.Fan
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

private theorem caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 1 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.bc,rev h.bd,h.cd,h.dc,h.ad,h.da,
    h.ab,h.ac,h.bc,h.bd]

private theorem forward (w : Setup es L [a,b,c,d] t)
    (ch : Shape es a b c d) (pts : Points es L a d) :
    Quad.Transitive es L [a,b,c,d] := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ab := direct (Outer.loose w (a:=a) (b:=b) (by simp) (by simp) nd.1.1) ch.ab
  have ac := direct (Outer.loose w (a:=a) (b:=c) (by simp) (by simp) nd.1.2.1) ch.ac
  have bc := direct (Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1) ch.bc
  have bd := direct (Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2) ch.bd
  have lcd := Outer.loose w (a:=c) (b:=d) (by simp) (by simp) nd.2.2
  have ldc := Outer.loose w (a:=d) (b:=c) (by simp) (by simp) (Ne.symm nd.2.2)
  rcases points_total lcd ldc with cd | dc
  · exact ⟨a,b,c,d,.refl _,ab,ac,pts,bc,bd,cd⟩
  · exact ⟨a,b,d,c,.cons _ (.cons _ (.swap _ _ _)),ab,pts,ac,bd,bc,dc⟩

theorem score (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (rev : ¬Points es L a d) :
    deg es a + deg es b + deg es c + deg es d ≤
      (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lbc := Outer.loose w (a:=b) (b:=c) (by simp) (by simp) nd.2.1.1
  have lbd := Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  obtain ⟨f,P,Q,R,sp⟩ := first w cl ch
  obtain ⟨g,U,S,T,bb⟩ := Outer.two_out lbc lbd ch.bc ch.bd nd.2.2
    (Outer.no_back w cl (a:=b) (b:=c) (by simp) (by simp) ch.bc)
    (Outer.no_back w cl (a:=b) (b:=d) (by simp) (by simp) ch.bd)
  obtain ⟨z,l,da,no,ban⟩ := back w cl ch sp rev
  obtain ⟨ca,cb,cc',cd⟩ := caps w ch
  by_cases dc : Points es L d c
  · obtain ⟨h,V,W,X,Y,cc,dd⟩ := relay w cl ch da dc
    obtain ⟨M,cert⟩ := Relay.assemble sp.tri bb cc dd sp.ban
    exact Relay.pay w cert ⟨ca,by omega,by omega,cd⟩ (Relay.layer f g h z)
      (Relay.layer_mono f g h z) (Relay.layer_cap f g h z) (Relay.layer_point f g h z)
  obtain ⟨h,V,W,X,Y,cc,dd,hy⟩ := turn w cl ch da dc ban
  by_cases flag : (f || z) = true
  · have ct : Through es L a b c d f h true P Q V W X Y := by
      cases f <;> cases z <;> first | exact cc | contradiction | exact ⟨cc.pc,cc.ev,cc.ew,cc.mc,cc.md⟩
    have dt : EndD es L a b c d f true P Q X Y := by
      cases f <;> cases z <;> first | exact dd | contradiction | exact ⟨dd.pd,dd.ex,dd.ey,dd.md,dd.ma⟩
    obtain ⟨M,cert⟩ := Turn.assemble sp.tri bb ct dt (no flag)
    exact Turn.pay w cert ⟨ca,cb,by omega,by omega⟩ (Turn.layer f g h)
      (Turn.layer_mono f g h) (Turn.layer_cap f g h) (Turn.layer_point f g h)
  · have q : (f || z) = false := Bool.eq_false_iff.mpr flag
    obtain ⟨rfl,cy⟩ := hy q
    simp at q
    obtain ⟨rfl,rfl⟩ := q
    obtain ⟨M,cert⟩ := Bend.assemble sp.tri bb cc dd (fun i hi ri => sp.ban i hi (.inr ri)) cy
    exact Bend.pay w cert ⟨ca,by omega,cc',cd⟩ (Bend.layer g)
      (Bend.layer_mono g) (Bend.layer_cap g) (Bend.layer_point g)

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    Quad.Scored es L [a,b,c,d] t := by
  by_cases ad : Points es L a d
  · exact Quad.Scored.of_order w cl (forward w ch ad)
  · exact ⟨a,b,c,d,.refl _,score w cl ch ad⟩

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) c (by simp)).mpr sh.ac,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    (eq b (by simp) d (by simp)).mpr sh.bd,
    fun e => sh.ad ((eq a (by simp) d (by simp)).mp e),
    fun e => sh.da ((eq d (by simp) a (by simp)).mp e),
    fun e => sh.cd ((eq c (by simp) d (by simp)).mp e),
    fun e => sh.dc ((eq d (by simp) c (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Fan
