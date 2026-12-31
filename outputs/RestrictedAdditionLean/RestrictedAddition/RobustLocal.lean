import RestrictedAddition.CriticalNormal

namespace RA.Realize
open Grouped

variable {L R T : List Nat} {es fs : History} {t δ : Nat}

/-- The ordinary charge counts at most t operations at a row and ignores
the orientation of every pair touching a distinguished vertex. -/
def ordinaryCharge (es : History) (L : List Nat) (r t : Nat) :=
  (L.map fun i => min t (ordinary es L i + r)).sum

theorem charge_balance (w : Setup es L R t) :
    (L.map (deg es)).sum + (L.map (room es R t)).sum = ordinaryCharge es L R.length t := by
  rw [← sum_plus]
  unfold ordinaryCharge
  congr 1
  apply List.map_congr_left
  intro i hi
  have iv := List.mem_append_right R hi
  have := (degree_width w.nd w.hi w.hf iv).1
  have := (width_spec w.nd w.hi iv).mpr (w.cap i iv)
  have := degree_parts w i
  have lim : sends es R i ≤ R.length := List.length_filter_le _ _
  unfold room
  omega

theorem Critical.length_eq (c : Critical es L R t δ) :
    ordinaryCharge es L R.length t + unitBound R.length R.length + δ = es.length := by
  have e := degree_sum_on c.setup.nd c.setup.hi
  rw [List.map_append,List.sum_append] at e
  have := c.eq
  rw [← charge_balance c.setup]
  omega

/-- The new history may change every edge. Only the length, the fixed
capacity, cleanliness and total ordinary charge are relevant. If less
than δ is lost, all designated vertices remain genuinely exceptional. -/
theorem Critical.retain (c : Critical es L R t δ) (w : Setup fs T R t)
    (same : T.length = L.length)
    (good : es.length + ordinaryCharge fs T R.length t <
      fs.length + ordinaryCharge es L R.length t + δ) :
    ∃ d, Critical fs T R t d ∧
      es.length + ordinaryCharge fs T R.length t + d =
        fs.length + ordinaryCharge es L R.length t + δ := by
  let d := fs.length - (ordinaryCharge fs T R.length t + unitBound R.length R.length)
  have := c.length_eq
  have b := charge_balance w
  have e := degree_sum_on w.nd w.hi
  rw [List.map_append,List.sum_append] at e
  exact ⟨d,⟨w,c.small,by unfold d; omega,by unfold d; omega,c.mini,
    fun z lt => c.miniL z (by omega)⟩,by unfold d; omega⟩

theorem charge_mono (sub : fs.Sublist es) (L : List Nat) (r t : Nat) (fr : fresh fs) :
    ordinaryCharge fs L r t ≤ ordinaryCharge es L r t := by
  suffices ∀ X : List Nat, (X.map fun i => min t (ordinary fs L i + r)).sum ≤
      (X.map fun i => min t (ordinary es L i + r)).sum by exact this L
  intro X
  induction X with
  | nil => simp
  | cons i X ih =>
    simp only [List.map_cons,List.sum_cons]
    have le : ordinary fs L i ≤ ordinary es L i := by
      apply List.Nodup.length_le_of_subset ((senders_nodup fr i).filter _)
      intro x hx
      obtain ⟨h,m⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨mem_senders.mpr (sub.subset (mem_senders.mp h)),m⟩
    omega

theorem Critical.restrict (c : Critical es L R t δ) (sub : fs.Sublist es)
    (clean : CleanRows fs L) (cost : es.length < fs.length + δ) :
    ∃ d, Critical fs L R t d ∧ fs.length + δ ≤ es.length + d := by
  have hf := c.setup.hf.sublist sub
  have w : Setup fs L R t := by
    refine ⟨fun e he => c.setup.hi e (sub.subset he),hf,c.setup.nd,
      c.setup.ho.imp (fun h e => h (sub.subset e)),clean,?_⟩
    intro i hi
    obtain ⟨S,h,len⟩ := c.setup.cap i hi
    exact ⟨S,fun _ a => h _ (pathMono sub a),len⟩
  have := charge_mono sub L R.length t hf
  obtain ⟨d,z,eq⟩ := c.retain w rfl (by omega)
  exact ⟨d,z,by omega⟩

/-- Deleting fewer than δ arbitrary operations into distinguished rows
cannot destroy every hidden delivery to even a single designated row.
One simultaneous permutation supplies a locked route to each such row. -/
theorem Critical.robust (c : Critical es L R t δ) (sub : fs.Sublist es)
    (keep : ∀ i ∈ L, ∀ j, (j,i) ∈ es → (j,i) ∈ fs)
    (cost : es.length < fs.length + δ) :
    ∃ g : History, g.Perm fs ∧ (∀ i j, path i j g → path i j fs) ∧
      PrefixRigid (R++L) g ∧
      (∀ x ∈ R, ∃ y ∈ R++L, y ≠ x ∧ (y,x) ∉ g ∧ LockedRoute y x g) ∧
      ∃ d, Critical g L R t d ∧ fs.length + δ ≤ es.length + d := by
  have clean : CleanRows fs L := fun x y yl ne hit =>
    keep y yl x (c.setup.hc x y yl ne (pathMono sub hit))
  obtain ⟨d,z,le⟩ := c.restrict sub clean cost
  obtain ⟨g,p,sh,r,rig⟩ := z.normalize
  exact ⟨g,p,sh,rig,fun _ hx => r.locked rig hx,d,r,le⟩

end RA.Realize
