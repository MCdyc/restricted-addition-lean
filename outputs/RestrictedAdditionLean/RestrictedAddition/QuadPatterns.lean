import RestrictedAddition.PairGraph

namespace RA.Quad
open Pair Gate Grouped

variable {es : History} {V L R : List Nat} {a b c d h t : Nat}

/-- Edge count in any topological order of a clear four-row history. -/
theorem count_forward (w : ClearFour V es R L) (p : [a,b,c,d].Perm R)
    (rev : [a,b,c,d].Pairwise (fun x y => (y,x) ∉ es)) :
    (induced es R).length =
      (if (a,b) ∈ es then 1 else 0) +
      (if (a,c) ∈ es then 1 else 0) +
      (if (a,d) ∈ es then 1 else 0) +
      (if (b,c) ∈ es then 1 else 0) +
      (if (b,d) ∈ es then 1 else 0) +
      (if (c,d) ∈ es then 1 else 0) := by
  rw [← induced_perm es p]
  let F : History := [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]
  have nd : es.Nodup := w.hf.imp fun h => h.1
  have sub : induced es [a,b,c,d] ⊆ F.filter (fun e => decide (e ∈ es)) := by
    rintro ⟨i,j⟩ e
    obtain ⟨m,x⟩ := List.mem_filter.mp e
    have ne : i ≠ j := (w.hi _ m).2.2
    refine List.mem_filter.mpr ⟨?_,decide_eq_true m⟩
    simp [List.pairwise_cons] at rev
    have ht : i ∈ [a,b,c,d] ∧ j ∈ [a,b,c,d] := of_decide_eq_true x
    simp at ht
    simp [F]
    grind
  have ndF : F.Nodup := by
    have distinct := p.symm.nodup (List.nodup_append.mp (w.p.symm.nodup w.nd)).1
    simp [F] at distinct ⊢
    grind
  have back : F.filter (fun e => decide (e ∈ es)) ⊆ induced es [a,b,c,d] := by
    rintro ⟨i,j⟩ e
    obtain ⟨x,m⟩ := List.mem_filter.mp e
    refine List.mem_filter.mpr ⟨of_decide_eq_true m,?_⟩
    simp [F] at x
    simp
    grind
  have len := Nat.le_antisymm
    (List.Nodup.length_le_of_subset (l₁:=induced es [a,b,c,d]) (nd.filter _) sub)
    (List.Nodup.length_le_of_subset (ndF.filter _) back)
  have step (x : Edge) (xs : History) :
      ((x :: xs).filter (fun e => decide (e ∈ es))).length =
        (if x ∈ es then 1 else 0) + (xs.filter (fun e => decide (e ∈ es))).length := by
    by_cases z : x ∈ es <;> simp [z, Nat.add_comm]
  rw [len]
  simp only [F,step,List.filter_nil,List.length_nil,Nat.add_zero,Nat.add_assoc]

/-- The missing unordered pairs have no common endpoint. -/
def Matching (es : History) (R : List Nat) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → a ≠ c →
    (a,b) ∉ es → (b,a) ∉ es → (a,c) ∉ es → (c,a) ∉ es → b = c

theorem Matching.four (w : ClearFour V es R L) (four : R.length = 4) (mat : Matching es R) :
    4 ≤ (induced es R).length := by
  have nd := (List.nodup_append.mp (w.p.symm.nodup w.nd)).1
  obtain ⟨T,p,forward⟩ :=
    direct_order w.hi w.hf (fun x y hx hy => w.cl x hx y hy) nd
  have len := p.length_eq.trans four
  match T with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  | [a,b,c,d] =>
    rw [count_forward w p forward]
    have dist := p.symm.nodup nd
    simp [List.pairwise_cons] at forward
    simp at dist
    have m {x y z : Nat} (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) (hz : z ∈ [a,b,c,d]) :=
      mat x (p.subset hx) y (p.subset hy) z (p.subset hz)
    have mabc := m (x:=a) (y:=b) (z:=c) (by simp) (by simp) (by simp)
    have mabd := m (x:=a) (y:=b) (z:=d) (by simp) (by simp) (by simp)
    have macd := m (x:=a) (y:=c) (z:=d) (by simp) (by simp) (by simp)
    have mbac := m (x:=b) (y:=a) (z:=c) (by simp) (by simp) (by simp)
    have mbad := m (x:=b) (y:=a) (z:=d) (by simp) (by simp) (by simp)
    have mbcd := m (x:=b) (y:=c) (z:=d) (by simp) (by simp) (by simp)
    have mcab := m (x:=c) (y:=a) (z:=b) (by simp) (by simp) (by simp)
    have mcad := m (x:=c) (y:=a) (z:=d) (by simp) (by simp) (by simp)
    have mcbd := m (x:=c) (y:=b) (z:=d) (by simp) (by simp) (by simp)
    have mdab := m (x:=d) (y:=a) (z:=b) (by simp) (by simp) (by simp)
    have mdac := m (x:=d) (y:=a) (z:=c) (by simp) (by simp) (by simp)
    have mdbc := m (x:=d) (y:=b) (z:=c) (by simp) (by simp) (by simp)
    clear mat m
    grind

set_option maxHeartbeats 2000000 in
theorem four_patterns (w : ClearFour V es R L) (p : [a,b,c,d].Perm R)
    (rev : [a,b,c,d].Pairwise (fun x y => (y,x) ∉ es))
    (cnt : (induced es R).length = 4) :
    ((a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,b) ∉ es ∧ (a,c) ∉ es) ∨
    ((a,c) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,b) ∉ es ∧ (a,d) ∉ es) ∨
    ((a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,b) ∉ es ∧ (b,c) ∉ es) ∨
    ((a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (c,d) ∈ es ∧ (a,b) ∉ es ∧ (b,d) ∉ es) ∨
    ((a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (a,b) ∉ es ∧ (c,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,c) ∉ es ∧ (a,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,d) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,c) ∉ es ∧ (b,c) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (c,d) ∈ es ∧ (a,c) ∉ es ∧ (b,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (a,c) ∉ es ∧ (c,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,d) ∉ es ∧ (b,c) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (b,c) ∈ es ∧ (c,d) ∈ es ∧ (a,d) ∉ es ∧ (b,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (a,d) ∉ es ∧ (c,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (c,d) ∈ es ∧ (b,c) ∉ es ∧ (b,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,d) ∈ es ∧ (b,c) ∉ es ∧ (c,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∉ es ∧ (c,d) ∉ es) := by
  rw [count_forward w p rev] at cnt
  clear w p rev
  repeat' split at cnt
  all_goals first | omega | grind

end RA.Quad
