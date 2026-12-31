import RestrictedAddition.CriticalLoss
import RestrictedAddition.StrongInduced
import RestrictedAddition.ReindexSet
import RestrictedAddition.Width

namespace RA
open Grouped

variable {B D : List Nat} {es : History} {h n m k : Nat}

/-- Number of labels above h, summed over rows. No cap is assumed. -/
def rowOverflow (B : List Nat) (es : History) (h : Nat) :=
  (B.map (fun i => width B es i - h)).sum

private theorem sum_balance {f g j : Nat → Nat} {r : Nat}
    (eq : ∀ i ∈ B, f i + g i ≤ j i + r) :
    (B.map f).sum + (B.map g).sum ≤ (B.map j).sum + B.length*r := by
  induction B with
  | nil => simp
  | cons i B ih =>
    have head := eq i List.mem_cons_self
    have rest := ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem diagonal {r s : Nat} (le : r ≤ s) : unitBound r s = unitBound r r := by
  unfold unitBound
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  omega

private theorem pad_identity (r b : Nat) (pos : 0 < h) :
    unitBound (r+b) (r+h) = unitBound r r + b*r + unitBound b h := by
  have eq := Pair.shifted (r:=r) (t:=h-1) b
  rw [Nat.add_assoc, Nat.sub_add_cancel pos, diagonal (show r ≤ r+h by omega)] at eq
  exact eq

private theorem new_prefix (nd : B.Nodup) : ∃ D, (D++B).Nodup ∧ D.length = B.length := by
  have ub : ∀ x ∈ B, x ≤ B.sum := by
    induction B with
    | nil => simp
    | cons a B ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · have := ih (List.nodup_cons.mp nd).2 x h
        omega
  refine ⟨List.range' (B.sum+1) B.length, List.nodup_append.mpr
    ⟨List.nodup_range',nd,?_⟩,List.length_range'⟩
  intro x hx y hy eq
  obtain ⟨i,_,e⟩ := List.mem_range'.mp hx
  have := ub y hy
  omega

/-- The padding construction converts an arbitrary overflow problem
to a uniform problem, with the same or greater amount of excess. -/
theorem overflow_of_size (u : ∀ g : History, inside (List.range (B.length+B.length)) g →
    fresh g → RowBound (B.length+B.length) (B.length+h) g →
    g.length ≤ unitBound (B.length+B.length) (B.length+h)) (nd : B.Nodup) (hi : inside B es)
    (hf : fresh es) (pos : 0 < h) :
    es.length ≤ unitBound B.length h + rowOverflow B es h := by
  obtain ⟨D,dn,dl⟩ := new_prefix nd
  let d := fun i => D.length - (width B es i - h)
  have cap : ∀ i ∈ B, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧
      S.length + d i ≤ D.length+h := by
    intro i hB
    obtain ⟨S,c,v⟩ := (width_spec nd hi hB).mp (Nat.le_refl _)
    have := width_le B es i
    exact ⟨S,c,by unfold d; omega⟩
  have ds : ∀ i ∈ B, d i ≤ D.length := fun _ _ => Nat.sub_le _ _
  obtain ⟨g,gi,gf,gr,_,_,_,total,db⟩ := pad_rows dn hi hf (by omega) ds cap
    (R:=B) (L:=[]) (by simp) (by simp [CleanRows])
  have bound := uniform_on_list_at (by rw [List.length_append,dl]; exact u) gi gf gr dn
  rw [List.map_append,List.sum_append,total,List.length_append,pad_identity _ _ pos] at bound
  have count := sum_balance (B:=B) (f:=deg es) (g:=fun _ => D.length)
    (j:=fun i => width B es i - h + deg g i) (r:=0) (by
      intro i hB
      have := db i hB
      unfold d at this
      omega)
  rw [List.map_const',List.sum_replicate_nat,degree_sum_on nd hi] at count
  have add (V : List Nat) :
      (V.map (fun i => width B es i - h + deg g i)).sum =
      (V.map (fun i => width B es i - h)).sum + (V.map (deg g)).sum := by
    induction V with
    | nil => simp
    | cons i V ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [add,Nat.mul_zero] at count
  unfold rowOverflow
  omega

theorem overflow_of_uniform (u : UniformSet) (nd : B.Nodup) (hi : inside B es)
    (hf : fresh es) (pos : 0 < h) :
    es.length ≤ unitBound B.length h + rowOverflow B es h :=
  overflow_of_size (fun g => u _ _ g (by omega)) nd hi hf pos

theorem overflow_two (nd : B.Nodup) (hi : inside B es)
    (hf : fresh es) (pos : 0 < h) (near : B.length ≤ h+2) :
    es.length ≤ unitBound B.length h + rowOverflow B es h :=
  overflow_of_size (fun _ => uniform_two (by omega) (by omega)) nd hi hf pos

/-- Conversely, localize any excess to the induced history, retaining
the additive error k and subtracting the size of the closed prefix. -/
theorem overflow_localize (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (b : CriticalBlock n m es D B)
    (bad : unitBound (D++B).length m + k < ((D++B).map (deg es)).sum) :
    let h := m-D.length
    let g := Pair.induced es B
    2 ≤ h ∧ h < B.length ∧ inside B g ∧ fresh g ∧
      unitBound B.length h + rowOverflow B g h + k < g.length := by
  let g := Pair.induced es B
  let h := m-D.length
  have short := b.short
  have big := b.crosses
  rw [List.length_append] at big
  have sz : 2 ≤ h := by unfold h; omega
  have db := List.nodup_append.mp b.nd
  have sl : g.Sublist es := List.filter_sublist
  have gi : inside B g := by
    intro e he
    obtain ⟨x,y⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    exact ⟨x,y,(hi _ (sl.subset he)).2.2⟩
  refine ⟨sz,by omega,gi,hf.sublist sl,?_⟩
  obtain ⟨d,ds,eq,cap,_⟩ := Pair.project_block hi hf hr b.nd
    (fun _ hB => b.sub (List.mem_append.mpr (.inr hB)))
    (fun x y e hB => b.closed x y e (List.mem_append.mpr (.inr hB)))
  have count := sum_balance (B:=B) (f:=deg es) (g:=fun i => width B g i - h)
    (j:=deg g) (r:=D.length) (by
      intro i hB
      obtain ⟨S,c,v⟩ := cap i hB
      have := (width_spec db.2.1 gi hB).mpr ⟨S,c,Nat.le_refl _⟩
      have de : deg es i = deg g i + d i := eq i hB
      have := ds i hB
      unfold h
      omega)
  rw [degree_sum_on db.2.1 gi] at count
  have pre := closed_count hi hf db.1 b.before
  have id := pad_identity D.length B.length (h:=h) (by omega)
  rw [show D.length+h=m by unfold h; omega] at id
  rw [List.length_append,id,List.map_append,List.sum_append] at bad
  change unitBound B.length h + rowOverflow B g h + k < g.length
  unfold rowOverflow
  omega

/-- One strongly connected graph at a time, with no restriction on
the row sizes. The threshold can differ from every actual row size. -/
def StrongOverflow : Prop :=
  ∀ (B : List Nat) (g : History) (h : Nat), B.Nodup → inside B g → fresh g →
    (∀ x ∈ B, ∀ y ∈ B, SameComponent g x y) → 2 ≤ h → h < B.length →
    g.length ≤ unitBound B.length h + rowOverflow B g h

theorem uniform_iff_strong_overflow : UniformSet ↔ StrongOverflow := by
  constructor
  · intro u B g h nd hi hf _ pos _
    exact overflow_of_uniform u nd hi hf (by omega)
  · intro strong n m es hm hi hf hr
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨D,B,b,loss⟩ := critical_find (k:=0) hm hi hf hr bad
    obtain ⟨pos,big,gi,gf,violate⟩ := overflow_localize hi hf hr b loss
    exact Nat.not_le_of_lt violate (strong B _ _ (List.nodup_append.mp b.nd).2.1 gi gf
      (critical_strong b) pos big)

end RA
