import RestrictedAddition.ActualProjection

namespace RA.Realize
open Grouped

/-- Extending the ambient range does not affect the order of a selected
    set of labels when the membership tests pick exactly the same set. -/
private theorem same_filter {n k : Nat} {P Q : Nat → Bool}
    (mem : ∀ i, i ∈ (List.range (n+k)).filter P ↔ i ∈ (List.range n).filter Q) :
    (List.range (n+k)).filter P = (List.range n).filter Q := by
  have eq : (List.range n).filter P = (List.range n).filter Q := by
    apply List.filter_congr
    intro i hi
    have small := List.mem_range.mp hi
    have big : i < n+k := by omega
    apply Bool.eq_iff_iff.mpr
    simpa only [List.mem_filter,List.mem_range,small,big,true_and] using mem i
  rw [List.range_add,List.filter_append,eq]
  suffices empty : ((List.range k).map (n+·)).filter P = [] by rw [empty,List.append_nil]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have big : i ∈ (List.range (n+k)).filter P := by
    rw [List.range_add,List.filter_append]
    exact List.mem_append_right _ hi
  have small := List.mem_range.mp (List.mem_filter.mp ((mem i).mp big)).1
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hi).1
  omega

/-- A tail with no old senders cannot fill in an old missing incidence.
    Clean ordinary rows give the converse inclusion after projection. -/
private theorem preserve {n k t : Nat} {V T : List Nat} {es tail : History}
    (hi : inside V es) (sub : V ⊆ List.range n) (old : exceptions n es ⊆ V)
    (w : Setup (es++tail) T (exceptions n es) t)
    (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (sw : exceptions n es ++ T ⊆ List.range (n+k)) :
    exceptions (n+k) (es++tail) = exceptions n es := by
  have ei : inside (List.range n) es := fun e he =>
    ⟨sub (hi e he).1,sub (hi e he).2.1,(hi e he).2.2⟩
  have gi : inside (List.range (n+k)) (es++tail) := fun e he =>
    ⟨sw (w.hi e he).1,sw (w.hi e he).2.1,(w.hi e he).2.2⟩
  obtain ⟨_,part,_⟩ := split_exceptions w.nd sw w.hi
  apply same_filter
  intro y
  constructor
  · intro hy
    have mem : y ∈ exceptions n es ++ T := part.subset (List.mem_append_left _ hy)
    refine (List.mem_append.mp mem).resolve_right ?_
    intro yt
    obtain ⟨yn,bad⟩ := List.mem_filter.mp hy
    have reg := (regular_spec gi (List.mem_range.mp yn)).mpr (fun x => w.hc x y yt)
    simp [reg] at bad
  · intro hy
    have yv := old hy
    have ym := sw (List.mem_append_left T hy)
    refine List.mem_filter.mpr ⟨ym,?_⟩
    simp
    apply Bool.eq_false_iff.mpr
    intro reg
    have full := (regular_spec gi (List.mem_range.mp ym)).mp reg
    have orig := (regular_spec ei (List.mem_range.mp (sub yv))).mpr (by
      intro x ne p
      have ed := full x ne (pathMono (List.sublist_append_left _ _) p)
      exact (List.mem_append.mp ed).resolve_right (ft x (source_mem hi yv p) y))
    have bad := (List.mem_filter.mp hy).2
    simp [orig] at bad

/-- Every excess can be realized with zero overflow, preserving both the
    ordered list of actual exceptional rows and its hidden incidences. -/
theorem actual_rows {n h : Nat} {V : List Nat} {es : History}
    (b : Loss V es h) (sub : V ⊆ List.range n) :
    ∃ m W g k, Loss W g k ∧ W ⊆ List.range m ∧ rowOverflow W g k = 0 ∧
      exceptions m g = exceptions n es ∧
      indirect g (exceptions m g) = indirect es (exceptions n es) ∧
      es.length + unitBound W.length k ≤
        g.length + unitBound V.length h + rowOverflow V es h := by
  obtain ⟨L,p,hc⟩ := split_exceptions b.1 sub b.2.1
  obtain ⟨tail,T,j,w,_,ft,hidden,zero,cost⟩ := exact_projection b p hc
  let W := exceptions n es ++ T
  have sw : W ⊆ List.range (n+(W.sum+1)) := by
    intro i hi
    have := List.mem_range.mp (Quad.labels W hi)
    exact List.mem_range.mpr (by omega)
  have old : exceptions n es ⊆ V := fun _ h => p.subset (List.mem_append_left L h)
  have eq := preserve b.2.1 sub old w ft sw
  refine ⟨_,_,_,j+1,⟨w.nd,w.hi,w.hf,Nat.zero_lt_succ j,?_⟩,sw,zero,eq,?_,cost⟩
  · have := b.2.2.2.2
    omega
  · rw [eq]
    exact hidden

end RA.Realize

