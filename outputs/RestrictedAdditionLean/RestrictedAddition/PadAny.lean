import RestrictedAddition.RemainingFour

namespace RA
open Grouped

private theorem disjoint_prefix {V : List Nat} (nd : V.Nodup) :
    ∃ D : List Nat, (D++V).Nodup ∧ D.length = V.length := by
  refine ⟨List.range' (V.sum+1) V.length,
    List.nodup_append.mpr ⟨List.nodup_range',nd,?_⟩,List.length_range'⟩
  intro x hx y hy eq
  obtain ⟨i,_,e⟩ := List.mem_range'.mp hx
  have := (List.perm_cons_erase hy).sum_nat
  rw [List.sum_cons] at this
  omega

private theorem padded_total {r h : Nat} (b : Nat) (pos : 0 < h) :
    unitBound (r+b) (r+h) = unitBound r r + b*r + unitBound b h := by
  have diag : unitBound r (r+h) = unitBound r r := by
    unfold unitBound
    congr 1
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    omega
  have eq := Pair.shifted (r:=r) (t:=h-1) b
  rw [Nat.add_assoc,Nat.sub_add_cancel pos,diag] at eq
  exact eq

private theorem balance_padding {V : List Nat} {f u cost : Nat → Nat} {r : Nat}
    (h : ∀ i ∈ V, f i + r ≤ u i + cost i) :
    (V.map f).sum + V.length * r ≤ (V.map u).sum + (V.map cost).sum := by
  induction V with
  | nil => simp
  | cons i V ih =>
    have front := h i List.mem_cons_self
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Padding converts the excess above a width threshold into uniform
    excess while preserving the distinguished rows and all original
    outgoing edges. The new capacity is larger than the original list. -/
theorem pad_any {V L R : List Nat} {g : History} {h : Nat}
    (nd : V.Nodup) (hi : inside V g) (hf : fresh g) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows g L) :
    ∃ (fs : History) (T : List Nat) (t : Nat),
      Setup fs T R t ∧ R.length ≤ t+1 ∧ V.length ≤ t ∧
      (∃ tail : History, fs = g ++ tail ∧ ∀ i ∈ V, ∀ j, (i,j) ∉ tail) ∧
      g.length + unitBound (R.length+T.length) (t+1) ≤
        ((R++T).map (deg fs)).sum + unitBound V.length h + rowOverflow V g h := by
  obtain ⟨D,dn,dl⟩ := disjoint_prefix nd
  let d := fun i => D.length - (width V g i - h)
  have ds : ∀ i ∈ V, d i ≤ D.length := fun _ _ => Nat.sub_le _ _
  have cap : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧
      S.length + d i ≤ D.length+h := by
    intro i iv
    obtain ⟨S,cover,len⟩ := (width_spec nd hi iv).mp (Nat.le_refl _)
    have limit := width_le V g i
    exact ⟨S,cover,by unfold d; omega⟩
  obtain ⟨fs,fi,ff,fr,pm,clean,tail,total,inc⟩ :=
    pad_rows dn hi hf (by omega) ds cap p hc
  obtain ⟨T,w,_,sum,size⟩ := local_setup (by omega) fi ff fr dn pm clean
  have card := p.length_eq
  rw [List.length_append] at card
  refine ⟨fs,T,D.length+h-1,w,by omega,by omega,tail,?_⟩
  have count := balance_padding (V:=V) (f:=deg g) (u:=deg fs)
    (cost:=fun i => width V g i - h) (r:=D.length) (by
      intro i iv
      rw [inc i iv]
      unfold d
      omega)
  rw [degree_sum_on nd hi] at count
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D.length+h),← size,← sum,
    List.length_append,padded_total _ pos,List.map_append,List.sum_append,total]
  unfold rowOverflow
  omega

end RA

