import RestrictedAddition.GatePairPay
import RestrictedAddition.GatePairCount
import RestrictedAddition.GatePairCut
import RestrictedAddition.GateGap

namespace RA.Gate
open Pair Grouped
variable {es g tail : History} {L R T V B D : List Nat} {a b c t n m : Nat}

/-- The missing direct edge still costs one label in b. The two-row
estimate now saves one unit, preventing a peak at a. -/
theorem hidden_bound (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (hid : hidden es a b) (link : Points es L a b) (n : ¬path b a es) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
  obtain ⟨lab,_,_,_⟩ := Tour.loose_triple w (D:=[]) (List.Perm.refl _)
  obtain ⟨l,cut⟩ := link
  obtain ⟨P,Q,U,E,D,k,avoid⟩ := pair_cut lab cut n
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨M,m⟩ := allocate w
  obtain ⟨u,e⟩ := (sharp_setup w sm).2 (by simp) bad M m
  have ab : a ≠ b := fun eq => n (eq ▸ pathRefl _ _)
  have eq := e.source a ⟨by simp,b,by simp,ab,hid⟩
  subst u
  have top := e.top
  have rest := e.rest b (by simp) ab.symm
  have pay := pair_pay w m k avoid
  have cost := pair_count_hidden w k hid
  simp only [List.length_cons,List.length_nil] at top rest
  omega

theorem along_bound (w : Setup es L R t) (sm : 3 ≤ t+1) (h : Along es L R) :
    ((R++L).map (deg es)).sum ≤ unitBound (R.length+L.length) (t+1) := by
  obtain ⟨x,y,z,p,hid,⟨l,h,_⟩,n⟩ := h
  rw [← ((p.append_right L).map (deg es)).sum_nat,← p.length_eq]
  exact hidden_bound (setup_perm w p) sm hid ⟨l,h⟩ n

theorem along_extend (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (hf : fresh (g++tail)) (p : (R++L).Perm B) (nd : (D++B).Nodup)
    (h : Along g L R) : Along (g++tail) (L++D) R := by
  obtain ⟨rs,ls⟩ := List.append_subset.mp p.subset
  obtain ⟨x,y,z,q,hid,xy,nyx⟩ := h
  have hx : x ∈ B := rs (q.subset (by simp))
  have hy : y ∈ B := rs (q.subset (by simp))
  exact ⟨x,y,z,q,⟨pathMono (List.sublist_append_left _ _) hid.1,
    fun e => (List.mem_append.mp e).elim hid.2 (ft x hx y)⟩,arrow_extend gi ft hf ls nd hx hy xy,
    fun h => nyx (restrict_path gi ft hy h)⟩

theorem local_along (hm : 0 < m) (hi : inside V es) (hf : fresh es)
    (hr : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m)
    (nd : V.Nodup) (p : (R++L).Perm V) (hc : CleanRows es L)
    (small : 3 ≤ m) (along : Along es L R) :
    (V.map (deg es)).sum ≤ unitBound V.length m := by
  obtain ⟨T,w,perm,len,sz⟩ := local_setup hm hi hf hr nd p hc
  obtain ⟨x,y,z,q,hid,xy,nyx⟩ := along
  have bound := along_bound w (by omega) ⟨x,y,z,q,hid,arrow_perm perm xy,nyx⟩
  rw [Nat.sub_add_cancel hm,← sz,← len] at bound
  exact bound

theorem critical_not_along (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (large : 3 ≤ m)
    (b : CriticalBlock n m es D B)
    (bad : unitBound (D++B).length m < ((D++B).map (deg es)).sum)
    (p : (R++L).Perm B) (clean : CleanRows (induced es B) L) :
    ¬Along (induced es B) L R := by
  intro h
  obtain ⟨fs,fi,ff,fr,pm,fc,⟨tail,eq,no⟩,cost⟩ := attach_block hi hf hr b p clean
  subst fs
  have gi : inside B (induced es B) := by
    intro e he
    obtain ⟨mem,z⟩ := List.mem_filter.mp he
    obtain ⟨x,y⟩ := of_decide_eq_true z
    exact ⟨x,y,(hi _ mem).2.2⟩
  have cov := along_extend gi no ff p b.nd h
  exact Nat.not_le_of_lt bad (Nat.le_trans cost
    (local_along (by omega) fi ff fr b.nd pm fc large cov))

end RA.Gate

namespace RA
open Gate Grouped
variable {es : History} {L R : List Nat} {n m : Nat}
theorem uniform_along (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (along : Along es L R) : es.length ≤ unitBound n m := by
  by_cases sm : m ≤ 3
  · exact small_rows_three hm sm hi hf hr
  have bound := local_along hm hi hf (fun i h => hr i (List.mem_range.mp h))
    List.nodup_range p hc (by omega) along
  rw [degree_sum_on List.nodup_range hi,List.length_range] at bound
  exact bound

end RA
