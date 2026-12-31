import RestrictedAddition.QuadCount

namespace RA.General
open Pair Grouped

theorem sum_idxOf {R : List Nat} (hd : R.Nodup) :
    (R.map (fun v => R.idxOf v)).sum = unitBound R.length R.length := by
  rw [diagonal_bound]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,hd.idxOf_getElem]

private noncomputable def total (es : History) (L M : List Nat) (v : Nat) (X : Pred) :=
  min (num M X : Int) ((num M (Knows es v) : Int) - num M (Ext L es X))

private theorem sum_pairs (R : List Nat) {f g u : Nat → Int}
    (pt : ∀ v, f v + g v ≤ u v) :
    (R.map f).sum + (R.map g).sum ≤ (R.map u).sum := by
  induction R with
  | nil => simp
  | cons v R ih =>
    have := pt v
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem aggregate {es : History} {L R M : List Nat} {X : Nat → Pred}
    (pt : ∀ i ∈ L, (R.map (fun v => Tri.bit (Parents es v i))).sum ≤
      (R.map (fun v => Quad.value es L v (X v) i)).sum)
    (sub : M ⊆ L) :
    (R.map (fun v => (num M (Parents es v) : Int))).sum ≤
      (R.map (fun v => total es L M v (X v))).sum := by
  induction M with
  | nil =>
    clear sub pt
    induction R <;> simp_all [total,num]
  | cons i M ih =>
    obtain ⟨hi,hs⟩ := List.cons_subset.mp sub
    have head := pt i hi
    have tail := ih hs
    have split :
        (R.map (fun v => (num (i::M) (Parents es v) : Int))).sum =
        (R.map (fun v => Tri.bit (Parents es v i))).sum +
        (R.map (fun v => (num M (Parents es v) : Int))).sum := by
      clear pt head tail ih
      induction R with
      | nil => simp
      | cons v R ihR =>
        simp only [List.map_cons,List.sum_cons]
        rw [Tri.num_cons]
        omega
    rw [split]
    apply Int.le_trans (Int.add_le_add head tail)
    apply sum_pairs
    intro v
    exact Tri.count_min i (X v) (Knows es v) (Ext L es (X v))


private theorem layer {es : History} {L R : List Nat} {t v u : Nat}
    (w : Setup es L R t) (hv : v ∈ R) (cap : sends es R v ≤ u) (X : Pred) :
    (deg es v : Int) + total es L L v X ≤
      (num L (Parents es v) : Int) + Tri.slots es L X (t-u) + u := by
  classical
  have self : num R (Parents es v) + 1 ≤ num R (Knows es v) := by
    let P := R.filter fun i => decide (Parents es v i)
    have mem {x : Nat} : x ∈ P ↔ x ∈ R ∧ Parents es v x := by simp [P]
    have nd : R.Nodup := (List.nodup_append.mp w.nd).1
    have clean : (v::P).Nodup := List.nodup_cons.mpr
      ⟨fun h => (w.hi _ (mem.mp h).2).2.2 rfl,nd.filter _⟩
    apply clean.length_le_of_subset
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_filter.mpr ⟨hv,decide_eq_true (pathRefl _ _)⟩
    · obtain ⟨hr,p⟩ := mem.mp h
      exact List.mem_filter.mpr ⟨hr,decide_eq_true (pathOfEdge p)⟩
  have sent : num R (Parents es v) = sends es R v := by
    unfold num sends
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    by_cases e : (x,v) ∈ es <;> simp [Parents,e]
  have bound := Tri.known_count w hv
  rw [Tri.degree_count w v]
  unfold total Tri.slots
  omega



private theorem add_layers {es : History} {L R S : List Nat} {t : Nat}
    (w : Setup es L R t) (X : Nat → Pred)
    (caps : ∀ v ∈ R, sends es R v ≤ R.idxOf v) (sub : S ⊆ R) :
    ((S.map (deg es)).sum : Int) + (S.map (fun v => total es L L v (X v))).sum ≤
      (S.map (fun v => (num L (Parents es v) : Int))).sum +
      ((S.map (fun v => Tri.slots es L (X v) (t - R.idxOf v))).sum : Int) +
      ((S.map (fun v => R.idxOf v)).sum : Int) := by
  induction S with
  | nil => simp
  | cons v S ih =>
    obtain ⟨hv,hs⟩ := List.cons_subset.mp sub
    have head := layer w hv (caps v hv) (X v)
    have tail := ih hs
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Aggregate arbitrary families of layers, reserving the position of each
    exceptional row for its incoming edges from other exceptional rows. -/
theorem general_count {es : History} {L R : List Nat} {t : Nat} {X : Nat → Pred}
    (w : Setup es L R t) (caps : ∀ v ∈ R, sends es R v ≤ R.idxOf v)
    (pt : ∀ i ∈ L, (R.map (fun v => Tri.bit (Parents es v i))).sum ≤
      (R.map (fun v => Quad.value es L v (X v) i)).sum) :
    (R.map (deg es)).sum ≤
      (R.map (fun v => Tri.slots es L (X v) (t - R.idxOf v))).sum +
      unitBound R.length R.length := by
  have pay := add_layers w X caps (List.Subset.refl R)
  have reserve := aggregate pt (List.Subset.refl L)
  rw [sum_idxOf (List.nodup_append.mp w.nd).1] at pay
  omega

end RA.General

