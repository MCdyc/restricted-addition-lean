import RestrictedAddition.InnerRegions
import RestrictedAddition.SideRegions
import RestrictedAddition.OuterBound

namespace RA.Quad
open Pair Grouped Gate

variable {es : History} {V L R : List Nat} {a b c d t : Nat}

/-- Six possible directed transfers remain in a topological order. -/
private theorem count_six (w : Setup es L [a,b,c,d] t)
    (rev : [a,b,c,d].Pairwise (fun x y => (y,x) ∉ es))
    (five : 5 ≤ (induced es [a,b,c,d]).length) :
    ((a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,b) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,c) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (a,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es ∧ (b,c) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (c,d) ∈ es ∧ (b,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∉ es) ∨
    ((a,b) ∈ es ∧ (a,c) ∈ es ∧ (a,d) ∈ es ∧ (b,c) ∈ es ∧ (b,d) ∈ es ∧ (c,d) ∈ es) := by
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
  have len := Nat.le_trans five (List.Nodup.length_le_of_subset (l₁:=induced es [a,b,c,d]) (nd.filter _) sub)
  clear sub
  have step (x : Edge) (xs : History) :
      ((x :: xs).filter (fun e => decide (e ∈ es))).length =
        (if x ∈ es then 1 else 0) + (xs.filter (fun e => decide (e ∈ es))).length := by
    by_cases z : x ∈ es <;> simp [z, Nat.add_comm]
  simp only [F,step,List.filter_nil,List.length_nil] at len
  clear w nd rev five
  grind

theorem induced_perm (es : History) (p : V.Perm R) : induced es V = induced es R := by
  unfold induced
  exact List.filter_congr fun e _ => by simp only [p.mem_iff]

theorem five_order (w : Setup es L R t) (cl : Clear es R)
    (four : R.length = 4) (five : 5 ≤ (induced es R).length) :
    ∃ a b c d, [a,b,c,d].Perm R ∧ (Ordered es L a b c d ∨ Inner.Chain es a b c d ∨
      Outer.Chain es a b c d ∨ Side.Chain es a b c d) := by
  have nd := (List.nodup_append.mp w.nd).1
  obtain ⟨T,p,forward⟩ :=
    direct_order w.hi w.hf (fun x y hx hy => cl x hx y hy) nd
  have len := p.length_eq.trans four
  match T with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  | [a,b,c,d] =>
    have wt := setup_perm w p
    rw [← induced_perm es p] at five
    have branches := count_six wt forward five
    have distinct := p.symm.nodup nd
    simp [List.pairwise_cons] at forward
    simp at distinct
    have lab := Outer.loose wt (a:=a) (b:=b) (by simp) (by simp) distinct.1.1
    have lac := Outer.loose wt (a:=a) (b:=c) (by simp) (by simp) distinct.1.2.1
    have lad := Outer.loose wt (a:=a) (b:=d) (by simp) (by simp) distinct.1.2.2
    have lbc := Outer.loose wt (a:=b) (b:=c) (by simp) (by simp) distinct.2.1.1
    have lbd := Outer.loose wt (a:=b) (b:=d) (by simp) (by simp) distinct.2.1.2
    have lcd := Outer.loose wt (a:=c) (b:=d) (by simp) (by simp) distinct.2.2
    rcases branches with ⟨ac,ad,bc,bd,cd,nab⟩ |
      ⟨ab,ad,bc,bd,cd,nac⟩ |
      ⟨ab,ac,bc,bd,cd,nad⟩ |
      ⟨ab,ac,ad,bd,cd,nbc⟩ |
      ⟨ab,ac,ad,bc,cd,nbd⟩ |
      ⟨ab,ac,ad,bc,bd,ncd⟩ |
      ⟨ab,ac,ad,bc,bd,cd⟩
    · rcases points_total lab (Outer.loose wt (by simp) (by simp) (Ne.symm distinct.1.1)) with pt | pt
      · exact ⟨a,b,c,d,p,Or.inl ⟨pt,direct lac ac,direct lad ad,direct lbc bc,direct lbd bd,direct lcd cd⟩⟩
      · exact ⟨b,a,c,d,(List.Perm.swap a b [c,d]).trans p,
          Or.inl ⟨pt,direct lbc bc,direct lbd bd,direct lac ac,direct lad ad,direct lcd cd⟩⟩
    · exact ⟨a,b,c,d,p,Or.inr (Or.inl ⟨ab,ad,bc,bd,cd,nac,forward.1.2.1⟩)⟩
    · exact ⟨a,b,c,d,p,Or.inr (Or.inr (Or.inl ⟨ab,ac,bc,bd,cd,nad,forward.1.2.2⟩))⟩
    · rcases points_total lbc (Outer.loose wt (by simp) (by simp) (Ne.symm distinct.2.1.1)) with pt | pt
      · exact ⟨a,b,c,d,p,Or.inl ⟨direct lab ab,direct lac ac,direct lad ad,pt,direct lbd bd,direct lcd cd⟩⟩
      · exact ⟨a,c,b,d,(List.Perm.cons a (List.Perm.swap b c [d])).trans p,
          Or.inl ⟨direct lac ac,direct lab ab,direct lad ad,pt,direct lcd cd,direct lbd bd⟩⟩
    · exact ⟨a,b,c,d,p,Or.inr (Or.inr (Or.inr ⟨ab,ac,ad,bc,cd,nbd,forward.2.1.2⟩))⟩
    · rcases points_total lcd (Outer.loose wt (by simp) (by simp) (Ne.symm distinct.2.2)) with pt | pt
      · exact ⟨a,b,c,d,p,Or.inl ⟨direct lab ab,direct lac ac,direct lad ad,direct lbc bc,direct lbd bd,pt⟩⟩
      · exact ⟨a,b,d,c,(List.Perm.cons a (List.Perm.cons b (List.Perm.swap c d []))).trans p,
          Or.inl ⟨direct lab ab,direct lad ad,direct lac ac,direct lbd bd,direct lbc bc,pt⟩⟩
    · exact ⟨a,b,c,d,p,Or.inl ⟨direct lab ab,direct lac ac,direct lad ad,direct lbc bc,direct lbd bd,direct lcd cd⟩⟩

end RA.Quad
