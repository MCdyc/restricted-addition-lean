import RestrictedAddition.GateChoose
import RestrictedAddition.GateBound
import RestrictedAddition.GateBuild
import RestrictedAddition.LocalSetup

namespace RA.Gate
open Pair Grouped

variable {es : History} {L R V : List Nat} {m t a b c : Nat}

theorem finish (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (bound : deg es a + deg es b + deg es c ≤ (L.map (room es [a,b,c] t)).sum + 3) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
  have pay := room_finish w sm
  rw [show [a,b,c].length = 3 from rfl,show unitBound 3 3 = 3 from rfl] at pay
  rw [List.map_append,List.sum_append]
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

theorem via_links (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (ab : Points es L a b) (ac : Points es L a c) (bc : Points es L b c)
    (ok : ¬path c a es ∨ path b a es ∨ path c b es) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
  obtain ⟨_,e⟩ := ab
  obtain ⟨_,f⟩ := ac
  obtain ⟨_,g⟩ := bc
  obtain ⟨_,_,h⟩ := build w e f g (by grind)
  exact finish w sm (certificate_bound w h e.rev f.rev g.rev)

theorem clear_perm (p : R.Perm V) (h : Clear es V) : Clear es R :=
  fun x hx y hy => h x (p.subset hx) y (p.subset hy)

theorem clear_order (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (cl : Clear es [a,b,c]) (ab : Points es L a b) (ac : Points es L a c)
    (bc : Points es L b c) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  obtain ⟨l,f⟩ := ac
  exact via_links w sm ab ⟨l,f⟩ bc
    (.inl fun e => f.rev (cl c (by simp) a (by simp) (Ne.symm nd.1.2) e))

/-- A vertex whose label reaches both others without a direct
transfer can be put last. -/
theorem sink (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (ca : (c,a) ∉ es) (cb : (c,b) ∉ es)
    (ac : path c a es) (bc : path c b es) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
  obtain ⟨lab,_,_,_⟩ := Tour.loose_triple w (D:=[]) (List.Perm.refl _)
  have lba : Loose es L b a :=
    ⟨lab.hi,lab.hf,(List.Perm.swap b a L).nodup lab.nd,lab.ho,lab.hc⟩
  have x := empty_cut (L:=L) ca (.inr ac)
  have y := empty_cut (L:=L) cb (.inr bc)
  rcases points_total lab lba with e | e
  · exact via_links w sm e x y (.inr (.inr bc))
  · have p : [b,a,c].Perm [a,b,c] := List.Perm.swap _ _ _
    rw [← ((p.append_right L).map (deg es)).sum_nat]
    exact via_links (setup_perm w p) sm e y x (.inr (.inr ac))

end RA.Gate
