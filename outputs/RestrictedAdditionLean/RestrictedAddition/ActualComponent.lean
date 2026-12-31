import RestrictedAddition.ActiveComponent
import RestrictedAddition.FourHidden

namespace RA.Realize.CoreCut
open Grouped Pair

variable {V L R T : List Nat} {es tail : History} {h t δ x y : Nat}

private theorem old_degree {V : List Nat} (nd : V.Nodup) (hi : inside V es)
    (hf : fresh es) (i : Nat) : deg es i = sends es V i := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (senders_nodup hf i) (nd.filter _)).mpr
  intro x
  simp only [List.mem_filter,mem_senders,decide_eq_true_eq]
  exact ⟨fun e => ⟨(hi _ e).1,e⟩,And.right⟩

private theorem parts (b : Loss V es h) (p : (R++L).Perm V) (i : Nat) :
    deg es i = sends es R i + ordinary es L i := by
  have no := (List.nodup_append.mp (p.symm.nodup b.1)).2.1
  have eq : sends es L i = ordinary es L i := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (no.filter _) ((senders_nodup b.2.2.1 i).filter _)).mpr
    intro x
    simp [mem_senders,and_comm]
  rw [old_degree b.1 b.2.1 b.2.2.1,← eq]
  unfold sends
  rw [← (p.filter _).length_eq,List.filter_append,List.length_append]


private theorem pull_back {W U : List Nat} (hi : inside V es)
    (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail) (sub : ∀ z ∈ V, z ∈ U → z ∈ W)
    (p : Back (induced (es++tail) U) y x) (hx : x ∈ V) :
    Back (induced es W) y x := by
  induction p with
  | here => exact .here
  | @prev i j he _ ih =>
    obtain ⟨mem,ok⟩ := List.mem_filter.mp he
    have e := (List.mem_append.mp mem).resolve_right (ft i hx j)
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    have hj : j ∈ V := (hi _ e).2.1
    exact .prev (List.mem_filter.mpr ⟨e,decide_eq_true ⟨sub _ hx a,sub _ hj b⟩⟩) (ih hj)

/-- An old vertex retained by the projected walk also passes the original
threshold test, even if some of the original rows overflowed. -/
private theorem pull_vertex (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (w : Setup (es++tail) T R t)
    (ft : ∀ i ∈ V, ∀ j, (i,j) ∉ tail)
    (slack : ∀ y, h - width V es y ≤ t+1 - width (R++T) (es++tail) y)
    (i : Nat) (iv : i ∈ V) (mem : i ∈ R++active (es++tail) T R t) :
    i ∈ R++active es L R (h-1) := by
  by_cases r : i ∈ R
  · exact List.mem_append_left _ r
  have il := (List.mem_append.mp (p.symm.subset iv)).resolve_left r
  obtain ⟨it,ac⟩ := List.mem_filter.mp ((List.mem_append.mp mem).resolve_left r)
  obtain ⟨high,miss⟩ := of_decide_eq_true ac
  have upper : width V es i ≤ deg es i + 1 := by
    apply (width_spec b.1 b.2.1 iv).mpr
    refine ⟨i::senders i es,?_,Nat.le_refl _⟩
    intro x px
    by_cases ne : x = i
    · exact List.mem_cons.mpr (.inl ne)
    exact List.mem_cons.mpr (.inr (mem_senders.mpr (hc x i il ne px)))
  have it' := List.mem_append_right R it
  have low := (degree_width w.nd w.hi w.hf it').1
  have cap := (width_spec w.nd w.hi it').mpr (w.cap i it')
  have same : sends (es++tail) R i = sends es R i := by
    unfold sends
    congr 1
    exact List.filter_congr fun x hx => by simp [ft x (p.subset (List.mem_append_left L hx)) i]
  have a := parts b p i
  have d := degree_parts w i
  have := slack i
  have := b.2.2.2.1
  apply List.mem_append_right
  exact List.mem_filter.mpr ⟨il,decide_eq_true (by constructor <;> omega)⟩

theorem actual_strong (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (prev : SmallerLocal R.length) :
    ∀ x ∈ R, ∀ y ∈ R, SameComponent (backbone es L R (h-1)) x y := by
  obtain ⟨_,T,j,w,sm,_,⟨tail,rfl,ft⟩,_,_,_,slack,_,_,_,cost⟩ :=
    FourHidden.pad_preserve b.1 b.2.1 b.2.2.1 b.2.2.2.1 p hc
  have lim := room_finish w sm
  rw [List.map_append,List.sum_append] at cost
  have := b.2.2.2.2
  let d := (R.map (deg (es++tail))).sum -
    ((T.map (room (es++tail) R j)).sum + unitBound R.length R.length)
  have c : CoreCut (es++tail) T R j d :=
    ⟨w,sm,by unfold d; omega,by unfold d; omega,prev⟩
  intro x hx y hy
  have sub := pull_vertex b p hc w ft slack
  exact ⟨pull_back b.2.1 ft sub (c.restricted_path hx hy) (p.subset (List.mem_append_left L hx)),
    pull_back b.2.1 ft sub (c.restricted_path hy hx) (p.subset (List.mem_append_left L hy))⟩

theorem four_strong (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) :
    ∀ x ∈ R, ∀ y ∈ R, SameComponent (backbone es L R (h-1)) x y :=
  actual_strong b p hc (by rw [four]; exact SmallerLocal.four)

end RA.Realize.CoreCut
