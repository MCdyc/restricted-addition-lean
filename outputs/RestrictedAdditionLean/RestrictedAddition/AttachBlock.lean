import RestrictedAddition.AttachPath
import RestrictedAddition.AttachDegree
import RestrictedAddition.PrefixClique
import RestrictedAddition.CrossEdges
import RestrictedAddition.CriticalBlock
import RestrictedAddition.ClosedCount

namespace RA
open Grouped

variable {D B L R : List Nat} {es : History} {n m : Nat}

theorem split_block (hi : inside (List.range n) es) (nd : B.Nodup)
    (sub : B ⊆ List.range n) :
    ∃ L, (exceptions n (Pair.induced es B) ++ L).Perm B ∧
      CleanRows (Pair.induced es B) L := by
  let g := Pair.induced es B
  have sl : g.Sublist es := List.filter_sublist
  have gi : inside (List.range n) g := fun e h => hi _ (sl.subset h)
  have inc : exceptions n g ⊆ B := fun {_} h => (internal_exceptions hi h).1
  have dn : (exceptions n g).Nodup := List.nodup_range.filter _
  let L := B.filter (fun i => regular n g i)
  have hn : (exceptions n g ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨dn,nd.filter _,?_⟩
    intro x hx y hy eq
    subst y
    have h := (List.mem_filter.mp hx).2
    simp [(List.mem_filter.mp hy).2] at h
  have mem : ∀ x, x ∈ exceptions n g ++ L ↔ x ∈ B := by
    intro x
    constructor
    · intro h
      rcases List.mem_append.mp h with z | z
      · exact inc z
      · exact (List.mem_filter.mp z).1
    · intro h
      simp [exceptions,L,h,sub h]
  refine ⟨L, (List.perm_ext_iff_of_nodup hn nd).mpr mem,?_⟩
  intro x y hy
  obtain ⟨h,r⟩ := List.mem_filter.mp hy
  exact (regular_spec gi (List.mem_range.mp (sub h))).mp r x

/-- Padding by a disjoint ordered prefix absorbs arbitrary row offsets. -/
theorem pad_rows {g : History} {d : Nat → Nat}
    (nd : (D++B).Nodup) (gi : inside B g) (gf : fresh g)
    (short : D.length ≤ m) (ds : ∀ i ∈ B, d i ≤ D.length)
    (cap : ∀ i ∈ B, ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧ S.length + d i ≤ m)
    (p : (R++L).Perm B) (hc : CleanRows g L) :
    ∃ fs : History, inside (D++B) fs ∧ fresh fs ∧
      (∀ i ∈ D++B, ∃ S : List Nat, (∀ x, path x i fs → x ∈ S) ∧ S.length ≤ m) ∧
      (R++(L++D)).Perm (D++B) ∧ CleanRows fs (L++D) ∧
      (∃ tail : History, fs = g ++ tail ∧ ∀ i ∈ B, ∀ j, (i,j) ∉ tail) ∧
      (D.map (deg fs)).sum = unitBound D.length D.length ∧
      ∀ i ∈ B, deg fs i = deg g i + d i := by
  have dn := (List.nodup_append.mp nd).1
  obtain ⟨q,qi,qf,qc,ql⟩ := prefix_clique dn
  obtain ⟨f,fx,ff,fl⟩ := cross_edges nd ds
  obtain ⟨fi,fr,db,dd⟩ := attach_structure nd gi fx qi gf ff qf
  have gs : g.Sublist (g++f++q) :=
    (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  have qs : q.Sublist (g++f++q) := List.sublist_append_right _ _
  have fs : f.Sublist (g++f++q) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  refine ⟨g++f++q,fi,fr,?_,?_,?_,?_,?_,?_⟩
  · intro i h
    rcases List.mem_append.mp h with h | h
    · refine ⟨D,?_,short⟩
      intro x hp
      have hh := attach_to_prefix nd gi fx qi h hp
      by_cases ne : x = i
      · exact ne.symm ▸ h
      exact (qi _ (qc _ _ h ne hh)).1
    · obtain ⟨S,cover,size⟩ := cap i h
      refine ⟨S ++ senders i f,?_,by rw [List.length_append,fl i h]; exact size⟩
      intro x hp
      exact List.mem_append.mpr
        ((attach_to_block nd gi fx qi h hp).imp (cover x) mem_senders.mpr)
  · rw [← List.append_assoc]
    exact (p.append_right D).trans List.perm_append_comm
  · intro x y h ne hp
    rcases List.mem_append.mp h with h | h
    · have hy : y ∈ B := p.subset (List.mem_append.mpr (.inr h))
      exact (attach_to_block nd gi fx qi hy hp).elim
        (fun r => gs.subset (hc x y h ne r)) (fun e => fs.subset e)
    · exact qs.subset (qc x y h ne (attach_to_prefix nd gi fx qi h hp))
  · refine ⟨f++q,List.append_assoc _ _ _,?_⟩
    intro i hi j h
    have im : i ∈ D := (List.mem_append.mp h).elim (fun z => (fx _ z).1) (fun z => (qi _ z).1)
    exact (List.nodup_append.mp nd).2.2 i im i hi rfl
  · rw [List.map_congr_left dd,ql]
  · intro i h
    rw [db i h]
    exact congrArg _ (fl i h)

/-- Replace all incoming operations by direct labels sent after the block.
Finishing with a full ordered prefix gives every prefix row a clean history.
The total number of operations does not decrease. -/
theorem attach_block (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (b : CriticalBlock n m es D B)
    (p : (R++L).Perm B) (hc : CleanRows (Pair.induced es B) L) :
    ∃ fs : History, inside (D++B) fs ∧ fresh fs ∧
      (∀ i ∈ D++B, ∃ S : List Nat, (∀ x, path x i fs → x ∈ S) ∧ S.length ≤ m) ∧
      (R++(L++D)).Perm (D++B) ∧ CleanRows fs (L++D) ∧
      (∃ tail : History, fs = Pair.induced es B ++ tail ∧ ∀ i ∈ B, ∀ j, (i,j) ∉ tail) ∧
      ((D++B).map (deg es)).sum ≤ ((D++B).map (deg fs)).sum := by
  have sub : B ⊆ List.range n := fun _ h => b.sub (List.mem_append.mpr (.inr h))
  obtain ⟨d,ds,eq,cap,_⟩ := Pair.project_block hi hf hr b.nd sub
    (fun x y e h => b.closed x y e (List.mem_append.mpr (.inr h)))
  let g := Pair.induced es B
  have sl : g.Sublist es := List.filter_sublist
  have gi : inside B g := by
    intro e h
    obtain ⟨x,y⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    exact ⟨x,y,(hi _ (sl.subset h)).2.2⟩
  obtain ⟨fs,fi,ff,fr,pm,fc,tail,total,db⟩ := pad_rows b.nd gi (hf.sublist sl)
    (by have := b.short; omega) ds cap p hc
  refine ⟨fs,fi,ff,fr,pm,fc,tail,?_⟩
  have bb : B.map (deg fs) = B.map (deg es) := by
    apply List.map_congr_left
    intro i h
    rw [db i h]
    exact (eq i h).symm
  have pre := closed_count hi hf (List.nodup_append.mp b.nd).1 b.before
  rw [List.map_append,List.sum_append,List.map_append,List.sum_append,bb,total]
  omega

end RA
