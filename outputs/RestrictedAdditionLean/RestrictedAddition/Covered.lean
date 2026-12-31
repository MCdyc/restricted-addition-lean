import RestrictedAddition.GateClear
import RestrictedAddition.GateExtend
import RestrictedAddition.GatePerm
import RestrictedAddition.RemainingThree

namespace RA.Gate
open Pair Grouped

variable {es g tail : History} {L R T V D B : List Nat} {n m : Nat}

theorem covered_perm (p : T.Perm L) (h : Covered es L R) : Covered es T R := by
  rcases h with cl | ⟨a,b,c,q,x,y,z⟩ | d
  · exact .inl cl
  · exact .inr (.inl ⟨a,b,c,q,arrow_perm p x,arrow_perm p y,arrow_perm p z⟩)
  · exact .inr (.inr d)

theorem covered_extend (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (hf : fresh (g++tail)) (p : (R++L).Perm B) (nd : (D++B).Nodup)
    (h : Covered g L R) : Covered (g++tail) (L++D) R := by
  obtain ⟨rs,ls⟩ := List.append_subset.mp p.subset
  have sl : g.Sublist (g++tail) := List.sublist_append_left _ _
  rcases h with cl | ⟨a,b,c,q,x,y,z⟩ | ⟨a,b,c,q,x,y⟩
  · left
    intro a ha b hb ne pa
    exact sl.subset (cl a ha b hb ne (restrict_path gi ft (rs ha) pa))
  · have ha : a ∈ B := rs (q.subset (by simp))
    have hb : b ∈ B := rs (q.subset (by simp))
    have hc : c ∈ B := rs (q.subset (by simp))
    exact .inr (.inl ⟨a,b,c,q,arrow_extend gi ft hf ls nd ha hb x,
      arrow_extend gi ft hf ls nd ha hc y,arrow_extend gi ft hf ls nd hb hc z⟩)
  · have hc : c ∈ B := rs (q.subset (by simp))
    exact .inr (.inr ⟨a,b,c,q,⟨pathMono sl x.1,
      fun e => (List.mem_append.mp e).elim x.2 (ft c hc a)⟩,⟨pathMono sl y.1,
      fun e => (List.mem_append.mp e).elim y.2 (ft c hc b)⟩⟩)

theorem local_covered (hm : 0 < m) (hi : inside V es) (hf : fresh es)
    (hr : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m)
    (nd : V.Nodup) (p : (R++L).Perm V) (hc : CleanRows es L)
    (three : R.length = 3) (small : 3 ≤ m) (cover : Covered es L R) :
    (V.map (deg es)).sum ≤ unitBound V.length m := by
  obtain ⟨T,w,perm,len,sz⟩ := local_setup hm hi hf hr nd p hc
  have bound := covered_bound w (by omega) three (covered_perm perm cover)
  rw [Nat.sub_add_cancel hm,← sz,← len] at bound
  exact bound

/-- At the critical component, even a single excess operation rules
out every one of the three contact certificates. -/
theorem critical_uncovered (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (large : 3 ≤ m)
    (b : CriticalBlock n m es D B)
    (bad : unitBound (D++B).length m < ((D++B).map (deg es)).sum)
    (p : (R++L).Perm B) (clean : CleanRows (induced es B) L) (three : R.length = 3) :
    ¬Covered (induced es B) L R := by
  intro h
  obtain ⟨fs,fi,ff,fr,pm,fc,⟨tail,eq,no⟩,cost⟩ := attach_block hi hf hr b p clean
  subst fs
  have gi : inside B (induced es B) := by
    intro e he
    obtain ⟨mem,z⟩ := List.mem_filter.mp he
    obtain ⟨x,y⟩ := of_decide_eq_true z
    exact ⟨x,y,(hi _ mem).2.2⟩
  have cov := covered_extend gi no ff p b.nd h
  exact Nat.not_le_of_lt bad (Nat.le_trans cost
    (local_covered (by omega) fi ff fr b.nd pm fc three large cov))

end RA.Gate

namespace RA
open Gate Grouped
variable {es : History} {L R : List Nat} {n m : Nat}

theorem uniform_covered (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) (cover : Covered es L R) :
    es.length ≤ unitBound n m := by
  by_cases sm : m ≤ 3
  · exact small_rows_three hm sm hi hf hr
  have bound := local_covered hm hi hf (fun i h => hr i (List.mem_range.mp h))
    List.nodup_range p hc three (by omega) cover
  rw [degree_sum_on List.nodup_range hi,List.length_range] at bound
  exact bound

theorem uniform_clear_three (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (three : (exceptions n es).length = 3)
    (cl : Clear es (exceptions n es)) : es.length ≤ unitBound n m := by
  obtain ⟨L,p,hc⟩ := exceptional_split hi
  exact uniform_covered hm hi hf hr p hc three (.inl cl)

def BlockCovered (n m : Nat) (B : List Nat) (g : History) : Prop :=
  let R := exceptions n g
  GoodBlock m g R ∨ (R.length = 3 ∧ ∃ L, (R++L).Perm B ∧ CleanRows g L ∧ Covered g L R)

theorem uniform_gate_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (ok : ∀ D B, CriticalBlock n m es D B → BlockCovered n m B (Pair.induced es B)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  have large : 3 < m := Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt bad (small_rows_three hm h hi hf hr)
  obtain ⟨D,B,b,loss,crit⟩ := critical_loss_at (k:=0) hm hi hf hr bad
  have many := crit.many
  rcases ok D B b with (few | ⟨three,full | no | sm⟩) | ⟨three,L,p,c,h⟩
  · omega
  · exact crit.incomplete three full
  · exact no (crit.tight (by omega) (by rw [three]; decide))
  · omega
  · exact critical_uncovered hi hf hr (by omega) b loss p c three h

end RA
