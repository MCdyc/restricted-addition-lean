import RestrictedAddition.ReductionLocal

namespace RA.Realize
open Grouped Pair

variable {V L R A : List Nat} {es tail : History} {h k : Nat}

theorem unseen_tail (hi : inside V es) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (sub : A ⊆ V) (y : Nat) : unseen (es++tail) A y = unseen es A y := by
  unfold unseen
  congr 1
  apply List.filter_congr
  intro x hx
  have eq : reaches x y (es++tail) = reaches x y es := by
    apply Bool.eq_iff_iff.mpr
    rw [reaches_spec,reaches_spec]
    exact ⟨Gate.restrict_path hi ft (sub hx),pathMono (List.sublist_append_left _ _)⟩
  simp [eq,ft _ (sub hx)]

theorem indirect_tail (hi : inside V es) (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (sub : R ⊆ V) : indirect (es++tail) R = indirect es R := by
  unfold indirect
  congr 1
  apply List.map_congr_left
  exact fun _ _ => unseen_tail hi ft (fun _ m => sub (List.mem_of_mem_erase m)) _

/-- A projection to a bounded history which preserves the old distinguished
rows and their hidden incidences. Its excess is at least the old excess. -/
theorem exact_projection (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L) :
    ∃ (tail : History) (T : List Nat) (j : Nat), Setup (es++tail) T R j ∧ R.length ≤ j+1 ∧
      (∀ i ∈ V, ∀ a, (i,a) ∉ tail) ∧ indirect (es++tail) R = indirect es R ∧
      rowOverflow (R++T) (es++tail) (j+1) = 0 ∧
      es.length + unitBound (R++T).length (j+1) ≤
        (es++tail).length + unitBound V.length h + rowOverflow V es h := by
  obtain ⟨nd,hi,hf,pos,_⟩ := b
  obtain ⟨_,T,j,w,sm,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  refine ⟨tail,T,j,w,sm,ft,indirect_tail hi ft (fun _ m => p.subset (List.mem_append_left L m)),
    no_overflow w.nd w.hi w.cap,?_⟩
  rwa [List.length_append,← degree_sum_on w.nd w.hi]

def SmallerLocal (k : Nat) : Prop :=
  ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < k → Local g T W j

theorem SmallerLocal.four : SmallerLocal 4 := by
  intro W g T j w sm lt
  exact Classical.byContradiction fun no => Nat.not_lt_of_ge (four_or_more w sm no) lt

/-- Both a global bound and a bound on hidden incidences at every
distinguished point, in terms of the original (unprojected) loss. -/
theorem actual_bound (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length)
    (diff : unitBound V.length h + rowOverflow V es h + k = es.length) :
    (R.length-1)*k + indirect es R ≤ unitBound R.length R.length ∧
    ∀ x ∈ R, k + ((R.erase x).map (unseen es [x])).sum + unseen es (R.erase x) x ≤
      R.length-1 := by
  obtain ⟨tail,T,j,w,sm,ft,eq,_,cost⟩ := exact_projection b p hc
  have lim := room_finish w sm
  have s := degree_sum_on w.nd w.hi
  rw [List.map_append,List.sum_append] at s
  rw [List.length_append] at cost
  have pos := b.2.2.2.2
  let d := (R.map (deg (es++tail))).sum -
    ((T.map (room (es++tail) R j)).sum + unitBound R.length R.length)
  have dk : k ≤ d := by unfold d; omega
  have e : (T.map (room (es++tail) R j)).sum + unitBound R.length R.length + d =
      (R.map (deg (es++tail))).sum := by unfold d; omega
  have big := four_or_more w sm (by unfold Local; omega)
  constructor
  · have a := flex_bound w sm prev e
    rw [eq] at a
    have := Nat.mul_le_mul_left (R.length-1) dk
    omega
  intro x hx
  have pt := point_bound w sm (by omega) prev e hx
  have sub : R ⊆ V := fun _ m => p.subset (List.mem_append_left L m)
  have sa : [x] ⊆ V := by simpa using sub hx
  have sb : R.erase x ⊆ V := fun _ m => sub (List.mem_of_mem_erase m)
  rw [unseen_tail b.2.1 ft sb x,funext (unseen_tail b.2.1 ft sa)] at pt
  omega

theorem actual_four (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) (positive : 0 < indirect es R) :
    es.length = unitBound V.length h + rowOverflow V es h + 1 ∧
    0 < indirect es R ∧ indirect es R ≤ 3 ∧
    ∀ x ∈ R, ((R.erase x).map (unseen es [x])).sum + unseen es (R.erase x) x ≤ 2 := by
  have bad := b.2.2.2.2
  let d := es.length - (unitBound V.length h + rowOverflow V es h)
  obtain ⟨g,pt⟩ := actual_bound b p hc (by rw [four]; exact SmallerLocal.four)
    (k:=d) (by unfold d; omega)
  rw [four,show unitBound 4 4 = 6 by decide] at g
  have : 0 < d := by unfold d; omega
  refine ⟨by unfold d at *; omega,by omega,by omega,?_⟩
  intro x hx
  have := pt x hx
  omega

end RA.Realize
