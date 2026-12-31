import RestrictedAddition.GeneralCycle

namespace RA.General
open Grouped Pair Gate

variable {V D R L : List Nat} {es : History} {x y z t δ h : Nat}

theorem direct_forces (ne : x ≠ y) (edge : (x,y) ∈ es) :
    Forces (Strong es L) x y := by
  refine ⟨ne,?_⟩
  rintro ⟨_,l,_⟩
  exact l.rev edge

/-- When a forced direction has no time-respecting path it must arise
from an ordinary root transfer followed by a contact in its late cone. -/
theorem gap_forces (base : Loose es L y x) (f : Forces (Strong es L) x y)
    (np : ¬path x y es) : Gap es L x y := by
  apply gap_of_forced base (fun e => np (pathOfEdge e))
  rintro ⟨l,o⟩
  exact f.2 ⟨l,o.1,o.1.late np⟩

theorem strong_clear (cl : Clear es D) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    Strong es L x y ↔ Points es L x y := by
  constructor
  · rintro ⟨l,o,_⟩
    exact ⟨l,o⟩
  · rintro ⟨l,o⟩
    exact ⟨l,o,o.late fun p => o.rev (cl y hy x hx ne.symm p)⟩

namespace Circuit

theorem direct_le (c : Circuit (Strong es L) D) (hi : inside V es) (hf : fresh es)
    (hx : x ∈ D) : deg (induced es D) x ≤ 1 := by
  obtain ⟨y,hy,f⟩ := c.incoming hx
  have sub : senders x (induced es D) ⊆ [y] := by
    intro z hz
    obtain ⟨e,m⟩ := List.mem_filter.mp (mem_senders.mp hz)
    have dz : z ∈ D := (of_decide_eq_true m).1
    exact List.mem_singleton.mpr (c.unique_in hx dz hy (direct_forces (hi _ e).2.2 e) f)
  exact (senders_nodup (hf.sublist List.filter_sublist) x).length_le_of_subset sub

theorem direct_bound (c : Circuit (Strong es L) D) (hi : inside V es) (hf : fresh es)
    (cl : Clear es D) : (induced es D).length < D.length := by
  obtain ⟨x,hx,src⟩ := source_of_direct hi hf (S:=fun i => i ∈ D)
    (fun a b ha hb => cl a ha b hb) (List.exists_mem_of_ne_nil _ c.nonempty)
  have zero : senders x (induced es D) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨e,m⟩ := List.mem_filter.mp (mem_senders.mp hy)
    exact src y (of_decide_eq_true m).1 e
  have bound (B : List Nat) (sub : B ⊆ D) :
      (B.map (deg (induced es D))).sum ≤ B.length := by
    induction B with
    | nil => simp
    | cons b B ih =>
      have ib := ih (List.cons_subset.mp sub).2
      have db := c.direct_le hi hf (List.cons_subset.mp sub).1
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  rw [← degree_sum_on c.nd (Quad.inside_induced hi D),
    ((List.perm_cons_erase hx).map _).sum_nat,List.map_cons,List.sum_cons]
  have z : deg (induced es D) x = 0 := by simp [deg,zero]
  have le := bound (D.erase x) List.erase_subset
  rw [List.length_erase_of_mem hx] at le
  have := List.length_pos_of_mem hx
  omega

theorem large (c : Circuit (Strong es L) D) (w : Setup es L R t)
    (sub : D ⊆ R) (cl : Clear es D) : 3 ≤ D.length := by
  apply c.nontrivial
  intro a ha b hb ne
  rw [strong_clear cl ha hb ne,strong_clear cl hb ha ne.symm]
  exact points_total (Outer.loose w (sub ha) (sub hb) ne)
    (Outer.loose w (sub hb) (sub ha) ne.symm)

theorem gap (c : Circuit (Strong es L) D) (w : Setup es L R t)
    (sub : D ⊆ R) (cl : Clear es D) :
    ∃ x ∈ D, ∃ y ∈ D, Forces (Strong es L) x y ∧ Strong es L x y ∧
      ¬path x y es ∧ ¬path y x es ∧ Gap es L x y ∧ ∀ z ∈ D, (z,y) ∉ es := by
  obtain ⟨y,hy,src⟩ := source_of_direct w.hi w.hf (S:=fun i => i ∈ D)
    (fun a b ha hb => cl a ha b hb) (List.exists_mem_of_ne_nil _ c.nonempty)
  obtain ⟨x,hx,f⟩ := c.incoming hy
  have nx : ¬path x y es := fun a => src x hx (cl x hx y hy f.1 a)
  have str := c.reversible (c.large w sub cl) hx hy f
  obtain ⟨_,p,_⟩ := str
  have ny : ¬path y x es := fun a => p.rev (cl y hy x hx f.1.symm a)
  exact ⟨x,hx,y,hy,f,c.reversible (c.large w sub cl) hx hy f,nx,ny,
    gap_forces (Outer.loose w (sub hy) (sub hx) f.1.symm) f nx,src⟩

/-- On at least four vertices, each nonadjacent pair allows cuts
in both directions. In particular the induced graph has no chord. -/
theorem free (c : Circuit (Strong es L) D) (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) {a : Nat} (ha : a ∈ D) (xz : Forces (Strong es L) x z)
    (ax : Forces (Strong es L) a x) (ne : x ≠ y) (zy : z ≠ y) (ay : a ≠ y) :
    Strong es L x y ∧ Strong es L y x := by
  constructor
  · exact Classical.byContradiction fun no =>
      ay (c.unique_in hx ha hy ax ⟨ne.symm,no⟩)
  · exact Classical.byContradiction fun no =>
      zy (c.unique_out hx hz hy xz ⟨ne,no⟩)

end Circuit

end RA.General
