import RestrictedAddition.Allocation
import RestrictedAddition.HiddenProject

namespace RA.Grouped

/-- A missing direct edge from an earlier exceptional row still costs
    one label in the terminal group. The projected degree includes it
    once, at its receiving row v. -/
theorem hidden_local {es : History} {L R A B : List Nat} {t x v : Nat}
    (w : Setup es L R t) (p : (A++B).Perm R) (size : B.length = 1 ∨ B.length = 2)
    (hx : x ∈ A) (hv : v ∈ B) (e : hidden es x v) :
    (B.map (deg es)).sum + 1 ≤ B.length*A.length + unitBound B.length B.length +
      (L.map (credit es L B [] A.length t)).sum := by
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ := hidden_project w p hx hv e
  have sl : (Pair.induced es (B++L)).Sublist es := List.filter_sublist
  have hf : fresh (Pair.induced es (B++L)) := List.Pairwise.sublist sl w.hf
  have ho := w.ho.imp (fun h e => h (sl.subset e))
  have sub : B.Sublist (A++B) := List.sublist_append_right _ _
  have nd := (sub.append_right L).nodup ((p.append_right L).symm.nodup w.nd)
  cases B with
  | nil => simp at hv
  | cons a B =>
    cases B with
    | nil =>
      have ev : v = a := List.mem_singleton.mp hv
      subst v
      have g := single (L:=L) (v:=a) hi hf nd ho hc d (ds a (by simp)) cap
        (credit es L [a] [] A.length t) (by
          intro i il _
          rw [ord i il]
          by_cases ha : (a,i) ∈ es <;>
            simp [Pair.edge,Pair.induced,credit,sends,il,ha])
      have ea := eq a (by simp)
      rw [ite_eq_left rfl] at ea
      rw [List.map_singleton,List.sum_singleton,ea]
      simpa [show unitBound 1 1 = 0 from rfl] using g
    | cons b B =>
      cases B with
      | cons => simp at size
      | nil =>
        have base : Pair.Base (Pair.induced es ([a,b]++L)) L a b := ⟨hi,hf,nd,ho,hc⟩
        have g := double base d (ds a (by simp)) (ds b (by simp)) cap
          (credit es L [a,b] [] A.length t) (by
            intro i il _
            rw [ord i il]
            by_cases ha : (a,i) ∈ es <;> by_cases hb : (b,i) ∈ es <;>
              simp [Pair.edge,Pair.induced,credit,sends,il,ha,hb])
        have ea := eq a (by simp)
        have eb := eq b (by simp)
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero,
          List.length_cons,List.length_nil,show unitBound 2 2 = 1 from rfl]
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [ite_eq_left rfl] at ea
          split at eb <;> omega
        · have ev := List.mem_singleton.mp hv
          rw [ite_eq_left ev.symm] at eb
          split at ea <;> omega

end RA.Grouped

