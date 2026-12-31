import RestrictedAddition.GroupSingle
import RestrictedAddition.GroupDouble
import RestrictedAddition.GroupProject

namespace RA.Grouped

variable {es : History} {L R A B F : List Nat} {t h : Nat}

private theorem sends_cons (v i : Nat) (B : List Nat) :
    sends es (v::B) i = Pair.edge es v i + sends es B i := by
  by_cases e : (v,i) ∈ es <;> simp [sends,Pair.edge,e,Nat.add_comm]

private theorem sends_inside {i : Nat} (hi : i ∈ L) :
    sends (Pair.induced es (B++L)) B i = sends es B i := by
  unfold sends
  congr 1
  exact List.filter_congr fun j hj => by simp [Pair.induced,hj,hi]

theorem group_bound (w : Setup es L R t) (p : (A++B++F).Perm R)
    (size : B.length = 1 ∨ B.length = 2) (fit : Fits es L B F A.length h) :
    (B.map (deg es)).sum ≤ B.length*h + unitBound B.length B.length +
      (L.map (credit es L B F A.length t)).sum := by
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := project w p fit
  have sl : (Pair.induced es (B++L)).Sublist es := List.filter_sublist
  have hf : fresh (Pair.induced es (B++L)) := List.Pairwise.sublist sl w.hf
  have ho := w.ho.imp (fun h e => h (sl.subset e))
  have sub : B.Sublist (A++B++F) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have nd := (sub.append_right L).nodup ((p.append_right L).symm.nodup w.nd)
  have pay (i : Nat) (il : i ∈ L) (z : zone es L B i) :
      min (B.length - sends (Pair.induced es (B++L)) B i)
        (t - (ordinary (Pair.induced es (B++L)) L i + h +
          sends (Pair.induced es (B++L)) B i)) ≤ credit es L B F A.length t i := by
    rw [sends_inside il,ord i il]
    have c := fit.2 i il z
    unfold credit
    omega
  cases B with
  | nil => simp at size
  | cons a B =>
    cases B with
    | nil =>
      have g := single (L:=L) (v:=a) hi hf nd ho hc d (ds a (by simp)) cap
        (credit es L [a] F A.length t) (by
          intro i il e
          simpa only [sends_cons,show ∀ f, sends f [] i = 0 from fun _ => rfl,
            Nat.add_zero,List.length_cons,List.length_nil] using pay i il ⟨a,by simp,e⟩)
      rw [List.map_singleton,List.sum_singleton,eq a (by simp)]
      simpa [show unitBound 1 1 = 0 from rfl] using g
    | cons b B =>
      cases B with
      | cons => simp at size
      | nil =>
        have base : Pair.Base (Pair.induced es ([a,b]++L)) L a b := ⟨hi,hf,nd,ho,hc⟩
        have g := double base d (ds a (by simp)) (ds b (by simp)) cap
          (credit es L [a,b] F A.length t) (by
            intro i il e
            have z : zone es L [a,b] i := e.elim (fun h => ⟨a,by simp,h⟩) (fun h => ⟨b,by simp,h⟩)
            have q := pay i il z
            simp only [sends_cons,show ∀ f, sends f [] i = 0 from fun _ => rfl,
              Nat.add_zero,List.length_cons,List.length_nil] at q
            simpa only [Nat.add_assoc] using q)
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero,eq a (by simp),
          eq b (by simp),List.length_cons,List.length_nil,show unitBound 2 2 = 1 from rfl]
        omega
end RA.Grouped
