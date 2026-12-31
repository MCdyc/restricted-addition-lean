import RestrictedAddition.QuadSelect
import RestrictedAddition.QuadComponents
import RestrictedAddition.QuadReduced
import RestrictedAddition.QuadExample

namespace RA.Quad
open Pair Gate Grouped

variable {V L R : List Nat} {es : History} {h n : Nat}

/-- Properties of a minimal induced obstruction in the zero-hidden-pair class.
The ordinary set may have shrunk, but all four exceptional vertices survive. -/
structure ZeroCore (n : Nat) (V : List Nat) (g : History) (R L : List Nat) (h : Nat)
    : Prop extends ClearFour V g R L where
  sub : V ⊆ List.range n
  exc : (exceptions n g).Perm R
  four_eq : R.length = 4
  zero : indirect g (exceptions n g) = 0
  hard : Hard g V R
  large : 4 ≤ h
  far : h+3 ≤ V.length
  below : low V g (h-1) + 2 ≤ h
  above : h ≤ low V g h
  small_size : V.length ≤ 4*(V.length-h)+2
  oneWay : ∀ x ∈ V, ∀ y ∈ V, SameComponent (forwardOnly g) x y
  cuts : ∀ X Y : List Nat, (Y++X).Perm V → X ≠ [] → Y ≠ [] →
    (induced g X).length + (induced g Y).length + (X.map (width Y g)).sum < g.length
  degree : ∀ x ∈ V, h + (induced g (V.erase x)).length + (width V g x - h) +
    ((V.erase x).filter (fun i => decide (h < width V g i) && reaches x i g)).length ≤ g.length
  decrease : ∀ x ∈ V, 1 + (induced g (V.erase x)).length + (width V g x - h) +
    ((V.erase x).filter (fun i => decide (width V g i < h) || reaches x i g)).length ≤ g.length
  minimal : Minimum (fun _ _ => True) V g

private theorem core_of_min (w : ClearFour V es R L) (sub : V ⊆ List.range n)
    (pos : 0 < h) (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (below : low V es (h-1) + 2 ≤ h) (above : h ≤ low V es h)
    (mini : Minimum (fun _ _ => True) V es) : ZeroCore n V es R L h := by
  obtain ⟨four,large,far⟩ := w.size pos bad
  have exc := actual w.nd sub w.hi w.hf pos w.p w.hc w.four bad
  have small := w.small pos bad (by
    intro x hx
    have := List.length_erase_of_mem hx
    exact mini _ List.erase_subset (by omega) (w.nd.erase x) _ (by omega) trivial)
  have short (X : List Nat) (sx : X ⊆ V) (lt : X.length < V.length) (nx : X.Nodup)
      (k : Nat) (pk : 0 < k) := mini X sx lt nx k pk trivial
  have ok (X : List Nat) (k : Nat) (sx : X ⊆ V) (lt : X.length < V.length)
      (nx : X.Nodup) (pk : 0 < k) :
      (induced es X).length ≤ unitBound X.length k + rowOverflow X es k :=
    Nat.le_trans (short X sx lt nx k pk)
      (Nat.add_le_add_left (MissingHunt.overflow_mono List.filter_sublist _ _) _)
  refine ⟨w,sub,exc,four,indirect_clear
    (exc.symm.nodup (List.nodup_append.mp (w.p.symm.nodup w.nd)).1)
    (clear_perm exc w.cl),hard_of_loss w.nd w.hi w.hf pos w.p w.hc w.cl four bad,
    large,far,below,above,small,?_,?_,incident_high w.nd w.hi pos far bad short,
    incident_drop w.nd w.hi (by omega) bad short,mini⟩
  · apply forward_strong
    intro X sx ne proper
    apply Classical.byContradiction
    intro no
    have cut := OneWay.partition_bound w.nd w.hf (fun e he => (w.hi e he).2.2) pos ok
      sx ne proper (fun i ix j jb jx e => Classical.byContradiction fun np =>
        no ⟨i,ix,j,jb,jx,e,np⟩)
    have eq : induced es V = es := List.filter_eq_self.mpr fun e he =>
      decide_eq_true ⟨(w.hi e he).1,(w.hi e he).2.1⟩
    rw [eq] at cut
    exact Nat.not_le_of_lt bad cut
  · intro X Y part xn yn
    obtain ⟨ny,nx,_⟩ := List.nodup_append.mp (part.symm.nodup w.nd)
    have px := List.length_pos_iff.mpr xn
    have py := List.length_pos_iff.mpr yn
    have len : Y.length + X.length = V.length := by
      simpa only [List.length_append] using part.length_eq
    apply Nat.lt_of_not_ge
    intro fee
    exact Nat.not_le_of_lt bad (OneWay.aggregate pos part fee
      (ok Y _ (fun _ i => part.subset (List.mem_append_left _ i)) (by omega) ny pos)
      (ok X _ (fun _ i => part.subset (List.mem_append_right _ i)) (by omega) nx (by omega)))

theorem zero_witness (w : ClearFour V es R L) (sub : V ⊆ List.range n)
    (pos : 0 < h) (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    ∃ X T j, X ⊆ V ∧ R ⊆ X ∧ ZeroCore n X (induced es X) R T j ∧
      unitBound X.length j + rowOverflow X (induced es X) j < (induced es X).length := by
  obtain ⟨X,T,k,sx,keep,q,pk,_,b,mini⟩ := select w pos bad (fun _ _ => True) trivial
  have far := (q.size pk b).2.2
  obtain ⟨j,pj,_,loss,below,above⟩ := best_threshold pk (by omega) b q.nd q.hi q.hf
  exact ⟨X,T,j,sx,keep,core_of_min q (sx.trans sub) pj loss below above mini,loss⟩

/-- A single cut separating two exceptional rows resolves the history
when the cross-label count pays for the crossing transfers. -/
theorem separating (w : ClearFour V es R L) (pos : 0 < h)
    {X Y : List Nat} (part : (Y++X).Perm V)
    (rx : ∃ a ∈ R, a ∈ X) (ry : ∃ b ∈ R, b ∈ Y)
    (fee : es.length ≤ (induced es X).length + (induced es Y).length +
      (X.map (width Y es)).sum) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  obtain ⟨ny,nx,dis⟩ := List.nodup_append.mp (part.symm.nodup w.nd)
  have good (Z : List Nat) (sub : Z ⊆ V) (nd : Z.Nodup) (miss : ∃ a ∈ R, a ∉ Z)
      (k : Nat) (pk : 0 < k) :
      (induced es Z).length ≤ unitBound Z.length k + rowOverflow Z es k := by
    obtain ⟨T,q⟩ := w.restrict sub nd
    apply Nat.le_trans _ (Nat.add_le_add_left
      (MissingHunt.overflow_mono (show (induced es Z).Sublist es from List.filter_sublist) Z k) _)
    apply Nat.le_of_not_lt
    intro bad
    have four := (q.size pk bad).1
    have eq : R.filter (fun i => decide (i ∈ Z)) = R :=
      List.Sublist.eq_of_length List.filter_sublist (Nat.le_antisymm
        (List.length_filter_le _ _) (by have := w.four; omega))
    obtain ⟨a,ra,out⟩ := miss
    exact out (of_decide_eq_true (List.filter_eq_self.mp eq _ ra))
  obtain ⟨a,ra,ax⟩ := rx
  obtain ⟨b,rb,by'⟩ := ry
  exact OneWay.aggregate pos part fee
    (good Y (fun _ i => part.subset (List.mem_append_left _ i)) ny
      ⟨a,ra,fun ay => dis a ay a ax rfl⟩ _ pos)
    (good X (fun _ i => part.subset (List.mem_append_right _ i)) nx
      ⟨b,rb,fun bx => dis b by' b bx rfl⟩ _ (by omega))

def ZeroStatement : Prop := ∀ (V : List Nat) (g : History) (R L : List Nat) (k : Nat),
  ClearFour V g R L → 0 < k → g.length ≤ unitBound V.length k + rowOverflow V g k

def RemainingZero : Prop := ∀ n V g R L k, ZeroCore n V g R L k →
  g.length ≤ unitBound V.length k + rowOverflow V g k

theorem zero_iff_remaining : ZeroStatement ↔ RemainingZero := by
  constructor
  · intro z n V g R L k c
    exact z V g R L k c.toClearFour (by have := c.large; omega)
  · intro z V g R L k w pos
    apply Nat.le_of_not_lt
    intro b
    obtain ⟨_,_,_,_,_,c,loss⟩ := zero_witness w (labels V) pos b
    exact Nat.not_le_of_lt loss (z _ _ _ _ _ _ c)

end RA.Quad
