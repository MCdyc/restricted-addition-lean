import RestrictedAddition.PairGraph
import RestrictedAddition.SpireBuild
import RestrictedAddition.SpireCert
import RestrictedAddition.SpirePay
import RestrictedAddition.SpireTable
import RestrictedAddition.FallBuild
import RestrictedAddition.FallCert
import RestrictedAddition.FallPay
import RestrictedAddition.FallTable
import RestrictedAddition.DropBuild
import RestrictedAddition.DropCert
import RestrictedAddition.DropPay
import RestrictedAddition.DropTable

import RestrictedAddition.TailSelect

namespace RA.Spire
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

theorem direct_caps (w : Setup es L [a,b,c,d] t) (h : Shape es a b c d) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 1 := by
  have nr (i) : (i,i) ∉ es := fun e => (w.hi _ e).2.2 rfl
  have rev {i j} (e : (i,j) ∈ es) : (j,i) ∉ es := fresh_asymm w.hf (w.hi _ e).2.2 e
  simp [sends,nr,rev h.ab,rev h.ac,rev h.bc,rev h.cd,h.ad,h.da,h.bd,h.db,
    h.ab,h.ac,h.bc,h.cd]

def Budget (es : History) (L : List Nat) (a b c d t : Nat) : Prop :=
  deg es a + deg es b + deg es c + deg es d ≤ (L.map (room es [a,b,c,d] t)).sum + 6

theorem from_certificate {m : Mode} {f : Bool} {M : Nat → Mask}
    (w : Setup es L [a,b,c,d] t) (ch : Shape es a b c d)
    (cert : Certificate es L a b c d m f M) : Budget es L a b c d t := by
  obtain ⟨ca,cb,cc,cd⟩ := direct_caps w ch
  refine pay w cert ?_ (layer m f) (layer_mono m f) (layer_cap m f) (layer_point m f)
  cases m <;> simp only [caps] <;> omega

theorem by_contacts (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Shape es a b c d)
    (mid : ¬Points es L a d → (∃ u, Tail.Contact es L b d u) →
      Drop.Hit es L a b c d → Budget es L a b c d t) :
    Quad.Scored es L [a,b,c,d] t := by
  refine ⟨a,b,c,d,.refl _,?_⟩
  obtain ⟨ca,cb,cc',cd⟩ := direct_caps w ch
  by_cases ad : Points es L a d
  · by_cases bd : Points es L b d
    · have p := fun {x y : Nat} (e : (x,y) ∈ es) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) =>
        direct (Outer.loose w hx hy (w.hi _ e).2.2) e
      exact Quad.Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) w
        ⟨p ch.ab (by simp) (by simp),p ch.ac (by simp) (by simp),ad,
          p ch.bc (by simp) (by simp),bd,p ch.cd (by simp) (by simp)⟩ cl
    obtain ⟨f,z,P,Q,R,U,S,T,V,W,X,Y,aa,bb,no,cc,dd⟩ := Fall.build w cl ch ad bd
    obtain ⟨M,cert⟩ := Fall.assemble aa bb no cc dd
    exact Fall.pay w cert ⟨ca,cb,by omega,by omega⟩ (Fall.layer f z)
      (Fall.layer_mono f z) (Fall.layer_cap f z) (Fall.layer_point f z)
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have bd := Outer.loose w (a:=b) (b:=d) (by simp) (by simp) nd.2.1.2
  have db := Outer.loose w (a:=d) (b:=b) (by simp) (by simp) (Ne.symm nd.2.1.2)
  rcases Tail.total bd db
    (fun q => ch.bd (cl b (by simp) d (by simp) nd.2.1.2 q))
    (fun q => ch.db (cl d (by simp) b (by simp) (Ne.symm nd.2.1.2) q)) with bdc | dbc
  · by_cases hit : Drop.Hit es L a b c d
    · exact mid ad bdc hit
    obtain ⟨u,ct⟩ := bdc
    obtain ⟨f,g,z,P,Q,R,U,S,T,V,W,X,Y,aa,no,bb,cc,dd⟩ :=
      Drop.build w cl ch ad (Tail.as_points ct ch.db) hit
    obtain ⟨M,cert⟩ := Drop.assemble aa no bb cc dd
    exact Drop.pay w cert ⟨ca,cb,by omega,by omega⟩ (Drop.layer f g z)
      (Drop.layer_mono f g z) (Drop.layer_cap f g z) (Drop.layer_point f g z)
  rcases build w cl ch ad dbc with
    ⟨f,z,h,P,Q,R,U,S,T,V,W,X,Y,J,r⟩ | ⟨f,h,P,Q,R,U,S,T,V,W,X,Y,J,r⟩ |
    ⟨h,P,Q,R,U,S,T,V,W,X,Y,J,K,r⟩ | ⟨h,P,Q,R,U,S,T,V,W,X,Y,J,K,r⟩
  · obtain ⟨M,cert⟩ := assemble_ab r
    exact from_certificate w ch cert
  · obtain ⟨M,cert⟩ := assemble_ba r
    exact from_certificate w ch cert
  · obtain ⟨M,cert⟩ := assemble_ac r
    exact from_certificate w ch cert
  · obtain ⟨M,cert⟩ := assemble_ca r
    exact from_certificate w ch cert

end RA.Spire
