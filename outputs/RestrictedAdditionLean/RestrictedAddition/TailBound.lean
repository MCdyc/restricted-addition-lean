import RestrictedAddition.PairGraph
import RestrictedAddition.TailBuild
import RestrictedAddition.TailCert
import RestrictedAddition.TailPay
import RestrictedAddition.TailTable

namespace RA.Tail
open Pair Gate Grouped

variable {es : History} {V L : List Nat} {a b c d h t : Nat}

/-- The three labels entering B and C, and the single one entering A,
    fit the capacities of every admissible direction of the two missing pairs. -/
private theorem limits (w : Setup es L [a,b,c,d] t) (ch : Shape es a b c d) (mode : Mode) :
    sends es [a,b,c,d] a ≤ (caps mode).a ∧ sends es [a,b,c,d] b ≤ (caps mode).b ∧
    sends es [a,b,c,d] c ≤ (caps mode).c ∧ sends es [a,b,c,d] d ≤ (caps mode).d := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  cases mode <;> simp [caps,sends,nr,rev ch.ab,rev ch.ac,rev ch.bc,rev ch.da,
    ch.bd,ch.db,ch.cd,ch.dc,ch.ab,ch.ac,ch.bc,ch.da]

private theorem of_certificate (w : Setup es L [a,b,c,d] t) (ch : Shape es a b c d)
    {mode : Mode} {f : Bool} (result : ∃ M, Certificate es L a b c d mode f M) :
    Quad.Scored es L [a,b,c,d] t := by
  obtain ⟨_,cert⟩ := result
  exact ⟨a,b,c,d,.refl _,pay w cert (limits w ch mode) (layer mode f)
    (layer_mono mode f) (layer_cap mode f) (layer_point mode f)⟩

theorem scored (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) : Quad.Scored es L [a,b,c,d] t := by
  rcases build w cl ch with ord | ⟨_,_,_,_,_,_,_,_,_,_,_,_,r⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,r⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,r⟩
  · have pm : [d,a,b,c].Perm [a,b,c,d] :=
      (List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[])).symm
    exact Quad.Scored.of_order w cl ⟨d,a,b,c,pm,ord⟩
  · exact of_certificate w ch (assemble_dagger r)
  · exact of_certificate w ch (assemble_bow r)
  · exact of_certificate w ch (assemble_low r)
  · exact of_certificate w ch (assemble_high r)

theorem pays (sh : Shape es a b c d) : Quad.Pays es [a,b,c,d] := by
  intro fs T k w cl eq
  apply scored w cl
  exact ⟨(eq a (by simp) b (by simp)).mpr sh.ab,
    (eq a (by simp) c (by simp)).mpr sh.ac,
    (eq b (by simp) c (by simp)).mpr sh.bc,
    (eq d (by simp) a (by simp)).mpr sh.da,
    fun e => sh.bd ((eq b (by simp) d (by simp)).mp e),
    fun e => sh.db ((eq d (by simp) b (by simp)).mp e),
    fun e => sh.cd ((eq c (by simp) d (by simp)).mp e),
    fun e => sh.dc ((eq d (by simp) c (by simp)).mp e)⟩

theorem overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : ([a,b,c,d]++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es [a,b,c,d]) (ch : Shape es a b c d) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Quad.Pays.overflow nd hi hf pos p hc cl (pays ch)

end RA.Tail

