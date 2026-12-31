import RestrictedAddition.QuadPatterns
import RestrictedAddition.DiamondBound
import RestrictedAddition.CrossBound
import RestrictedAddition.FanBound
import RestrictedAddition.ReflexBound
import RestrictedAddition.TailBound
import RestrictedAddition.ApexBound
import RestrictedAddition.BasinRegions
import RestrictedAddition.SpireShape

namespace RA
open Pair Gate Grouped
variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

namespace Flat

/-- Two sources point directly to both sinks. -/
structure Shape (es : History) (a b c d : Nat) : Prop where
  ac : (a,c) ∈ es
  ad : (a,d) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∈ es
  ab : (a,b) ∉ es
  ba : (b,a) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) : Quad.Scored es L [a,b,c,d] t := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ac := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ac).2.2) ch.ac
  have ad := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.ad).2.2) ch.ad
  have bc := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.bc).2.2) ch.bc
  have bd := direct (Outer.loose w (by simp) (by simp) (w.hi _ ch.bd).2.2) ch.bd
  have tab := points_total (Outer.loose w (a:=a) (b:=b) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  have tcd := points_total (Outer.loose w (a:=c) (b:=d) (by simp) (by simp) (by grind))
    (Outer.loose w (by simp) (by simp) (by grind))
  rcases tab with ab | ba <;> rcases tcd with cd | dc
  · exact Quad.Scored.of_order w cl ⟨a,b,c,d,(List.Perm.refl _),
      ⟨ab,ac,ad,bc,bd,cd⟩⟩
  · exact Quad.Scored.of_order w cl ⟨a,b,d,c,(((List.Perm.swap c d []).cons b).cons a),
      ⟨ab,ad,ac,bd,bc,dc⟩⟩
  · exact Quad.Scored.of_order w cl ⟨b,a,c,d,(List.Perm.swap a b [c,d]),
      ⟨ba,bc,bd,ac,ad,cd⟩⟩
  · exact Quad.Scored.of_order w cl ⟨b,a,d,c,((List.Perm.swap a b [d,c]).trans (((List.Perm.swap c d []).cons b).cons a)),
      ⟨ba,bd,bc,ad,ac,dc⟩⟩

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) c (by simp)).mpr sh.ac,
    (eq a (by simp) d (by simp)).mpr sh.ad,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    (eq b (by simp) d (by simp)).mpr sh.bd,
    fun e => sh.ab ((eq a (by simp) b (by simp)).mp e),
    fun e => sh.ba ((eq b (by simp) a (by simp)).mp e),
    fun e => sh.cd ((eq c (by simp) d (by simp)).mp e),
    fun e => sh.dc ((eq d (by simp) c (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end Flat

namespace Quad

/-- Four direct transfers on four clear rows, up to relabelling. -/
inductive Shape (es : History) (a b c d : Nat) : Prop where
  | flat : Flat.Shape es a b c d → Shape es a b c d
  | diamond : Diamond.Shape es a b c d → Shape es a b c d
  | cross : Cross.Shape es a b c d → Shape es a b c d
  | fan : Fan.Shape es a b c d → Shape es a b c d
  | reflex : Reflex.Shape es a b c d → Shape es a b c d
  | tail : Tail.Shape es a b c d → Shape es a b c d
  | apex : Apex.Shape es a b c d → Shape es a b c d
  | basin : Basin.Shape es a b c d → Shape es a b c d
  | spire : Spire.Shape es a b c d → Shape es a b c d

theorem four_shapes (w : ClearFour V es R L) (four : R.length = 4)
    (cnt : (induced es R).length = 4) :
    ∃ a b c d, [a,b,c,d].Perm R ∧ Shape es a b c d := by
  have nd := (List.nodup_append.mp (w.p.symm.nodup w.nd)).1
  obtain ⟨T,p,forward⟩ :=
    direct_order w.hi w.hf (fun x y hx hy => w.cl x hx y hy) nd
  have len := p.length_eq.trans four
  match T with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  | [a,b,c,d] =>
    have pat := four_patterns w p forward cnt
    simp [List.pairwise_cons] at forward
    obtain ⟨⟨nba,nca,nda⟩,⟨ncb,ndb⟩,ndc⟩ := forward
    rcases pat with
      ⟨ad,bc,bd,cd,nab,nac⟩ |
      ⟨ac,bc,bd,cd,nab,nad⟩ |
      ⟨ac,ad,bd,cd,nab,nbc⟩ |
      ⟨ac,ad,bc,cd,nab,nbd⟩ |
      ⟨ac,ad,bc,bd,nab,ncd⟩ |
      ⟨ab,bc,bd,cd,nac,nad⟩ |
      ⟨ab,ad,bd,cd,nac,nbc⟩ |
      ⟨ab,ad,bc,cd,nac,nbd⟩ |
      ⟨ab,ad,bc,bd,nac,ncd⟩ |
      ⟨ab,ac,bd,cd,nad,nbc⟩ |
      ⟨ab,ac,bc,cd,nad,nbd⟩ |
      ⟨ab,ac,bc,bd,nad,ncd⟩ |
      ⟨ab,ac,ad,cd,nbc,nbd⟩ |
      ⟨ab,ac,ad,bd,nbc,ncd⟩ |
      ⟨ab,ac,ad,bc,nbd,ncd⟩
    · exact ⟨d,b,c,a,((List.Perm.swap b d [c,a]).trans (((List.Perm.swap c d [a]).cons b).trans ((((List.Perm.swap a d []).cons c).cons b).trans (((List.Perm.swap a c [d]).cons b).trans (List.Perm.swap a b [c,d]))))).trans p,
        .basin ⟨bd,cd,ad,bc,nba,nab,nca,nac⟩⟩
    · exact ⟨b,c,d,a,((((List.Perm.swap a d []).cons c).cons b).trans (((List.Perm.swap a c [d]).cons b).trans (List.Perm.swap a b [c,d]))).trans p,
        .reflex ⟨bc,bd,cd,ac,nba,nab,nda,nad⟩⟩
    · exact ⟨d,a,c,b,((List.Perm.swap a d [c,b]).trans (((List.Perm.swap c d [b]).cons a).trans ((((List.Perm.swap b d []).cons c).cons a).trans ((List.Perm.swap b c [d]).cons a)))).trans p,
        .basin ⟨ad,cd,bd,ac,nab,nba,ncb,nbc⟩⟩
    · exact ⟨a,c,d,b,((((List.Perm.swap b d []).cons c).cons a).trans ((List.Perm.swap b c [d]).cons a)).trans p,
        .reflex ⟨ac,ad,cd,bc,nab,nba,ndb,nbd⟩⟩
    · exact ⟨a,b,c,d,p,
        .flat ⟨ac,ad,bc,bd,nab,nba,ncd,ndc⟩⟩
    · exact ⟨b,c,d,a,((((List.Perm.swap a d []).cons c).cons b).trans (((List.Perm.swap a c [d]).cons b).trans (List.Perm.swap a b [c,d]))).trans p,
        .tail ⟨bc,bd,cd,ab,nca,nac,nda,nad⟩⟩
    · exact ⟨d,a,b,c,((List.Perm.swap a d [b,c]).trans (((List.Perm.swap b d [c]).cons a).trans (((List.Perm.swap c d []).cons b).cons a))).trans p,
        .basin ⟨ad,bd,cd,ab,nac,nca,nbc,ncb⟩⟩
    · exact ⟨a,b,c,d,p,
        .cross ⟨ab,ad,bc,cd,nac,nca,nbd,ndb⟩⟩
    · exact ⟨a,b,d,c,(((List.Perm.swap c d []).cons b).cons a).trans p,
        .fan ⟨ab,ad,bd,bc,nac,nca,ndc,ncd⟩⟩
    · exact ⟨a,b,c,d,p,
        .diamond ⟨ab,ac,bd,cd,nad,nda,nbc,ncb⟩⟩
    · exact ⟨a,b,c,d,p,
        .spire ⟨ab,ac,bc,cd,nad,nda,nbd,ndb⟩⟩
    · exact ⟨a,b,c,d,p,
        .fan ⟨ab,ac,bc,bd,nad,nda,ncd,ndc⟩⟩
    · exact ⟨a,c,d,b,((((List.Perm.swap b d []).cons c).cons a).trans ((List.Perm.swap b c [d]).cons a)).trans p,
        .apex ⟨ac,ad,ab,cd,ncb,nbc,ndb,nbd⟩⟩
    · exact ⟨a,b,d,c,(((List.Perm.swap c d []).cons b).cons a).trans p,
        .apex ⟨ab,ad,ac,bd,nbc,ncb,ndc,ncd⟩⟩
    · exact ⟨a,b,c,d,p,
        .apex ⟨ab,ac,ad,bc,nbd,ndb,ncd,ndc⟩⟩

end Quad
end RA
