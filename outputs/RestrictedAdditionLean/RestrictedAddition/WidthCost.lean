import RestrictedAddition.Overflow

namespace RA
open Grouped

/-- An exceptional row has at least one more label than the count of its
    direct senders and itself. Charge any excess above h to rowOverflow. -/
theorem overflow_exception_cap {n h : Nat} {B : List Nat} {es : History}
    (nd : B.Nodup) (sub : B ⊆ List.range n) (hi : inside B es)
    (hf : fresh es) (pos : 0 < h) :
    es.length + (exceptions n es).length ≤ B.length*(h-1) + rowOverflow B es h := by
  have insideN : inside (List.range n) es := fun e he =>
    ⟨sub (hi e he).1,sub (hi e he).2.1,(hi e he).2.2⟩
  have fixed : Pair.induced es B = es :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true ⟨(hi e he).1,(hi e he).2.1⟩)
  have exc : exceptions n es ⊆ B.filter (fun y => !(regular n es y)) := by
    intro y hy
    have hB := (internal_exceptions (B := B) insideN (y := y) (by rw [fixed]; exact hy)).1
    exact List.mem_filter.mpr ⟨hB,(List.mem_filter.mp hy).2⟩
  have en : (exceptions n es).Nodup := List.nodup_range.filter _
  have sum (V : List Nat) (hs : V ⊆ B) :
      (V.map (deg es)).sum + (V.filter (fun y => !(regular n es y))).length ≤
        V.length*(h-1) + (V.map (fun i => width B es i - h)).sum := by
    induction V with
    | nil => simp
    | cons i V ih =>
      have mem : i ∈ B := hs List.mem_cons_self
      have tail := ih (fun {_} hx => hs (List.mem_cons_of_mem _ hx))
      obtain ⟨le,full⟩ := degree_width nd hi hf mem
      have reg : deg es i + 1 = width B es i → regular n es i = true :=
        fun eq => (regular_spec insideN (List.mem_range.mp (sub mem))).mpr (full eq)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        List.map_cons,List.sum_cons]
      cases r : regular n es i with
      | true =>
        simp only [List.filter_cons,r,Bool.not_true,ite_false,Bool.false_eq_true]
        omega
      | false =>
        have ne : deg es i + 1 ≠ width B es i := by
          intro eq
          have := reg eq
          simp [r] at this
        simp only [List.filter_cons,r,Bool.not_false,ite_true,List.length_cons]
        omega
  have bound := sum B (fun _ hx => hx)
  rw [degree_sum_on nd hi] at bound
  exact Nat.le_trans (Nat.add_le_add_left (en.length_le_of_subset exc) _) bound

end RA

