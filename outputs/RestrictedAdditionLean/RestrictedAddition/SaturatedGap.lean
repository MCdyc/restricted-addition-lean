import RestrictedAddition.LocalSaturation
import RestrictedAddition.CriticalNormal
import RestrictedAddition.PadGap
import RestrictedAddition.SafePadding
import RestrictedAddition.LastPair

namespace RA.Realize
open Grouped

variable {L R : List Nat} {es : History} {t δ x y : Nat}

/-- Maximizing the number of operations and minimizing the reachabilities
of each prefix can be imposed on a single critical local history. -/
theorem Critical.normal_saturation (c : Critical es L R t δ) :
    ∃ f T d, Saturated f T R t d ∧ PrefixRigid (R++T) f ∧
      T.length = L.length ∧ es.length ≤ f.length := by
  obtain ⟨g,T,d,s,eq,more⟩ := c.saturate
  obtain ⟨f,p,_,u,rig⟩ := s.toCritical.normalize
  refine ⟨f,T,d,⟨u,?_⟩,rig,eq,by rw [p.length_eq]; exact more⟩
  intro h U w e b
  rw [p.length_eq]
  exact s.maximal w e b

namespace Saturated

private theorem last_setup (s : Saturated es L R t δ) (hx : x ∈ R++L)
    (hy : y ∈ R++L) (ne : x ≠ y) (no : ¬adj es x y) :
    inside (R++L) (es ++ [(x,y)]) ∧ fresh (es ++ [(x,y)]) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact s.setup.hi _ h
    rw [List.mem_singleton.mp h]
    exact ⟨hx,hy,ne⟩
  · refine List.pairwise_append.mpr ⟨s.setup.hf,by simp,?_⟩
    intro e he f hf
    rw [List.mem_singleton.mp hf]
    exact ⟨fun eq => no (.inl (eq ▸ he)),fun eq => no (.inr ((show e = (y,x) from eq) ▸ he))⟩

theorem last_distinguished (s : Saturated es L R t δ) (hx : x ∈ R++L)
    (hy : y ∈ R) (ne : x ≠ y) (no : ¬adj es x y) :
    t+1 < width (R++L) es y + Quad.extra (R++L) es x y := by
  apply Nat.lt_of_not_ge
  intro ok
  obtain ⟨hi,hf⟩ := s.last_setup hx (List.mem_append_left L hy) ne no
  have cl : CleanRows (es ++ [(x,y)]) L := by
    intro a b hb diff h
    have d : b ≠ y := fun e => (List.nodup_append.mp s.setup.nd).2.2 y hy b hb e.symm
    exact List.mem_append_left _ (s.setup.hc _ _ hb diff
      ((Quad.path_last.mp h).resolve_right (fun u => d u.1)))
  have lim := s.extension (List.subset_append_left _ _) hi hf cl (by
    intro i h
    by_cases e : i = y
    · rw [e,Quad.width_last]
      exact ok
    rw [Quad.width_other e]
    exact (width_spec s.setup.nd s.setup.hi h).mpr (s.setup.cap i h))
  simp at lim
  omega

/-- An unused incoming operation into a slack ordinary row must bring a
new additional label if appended at the end. -/
theorem last_ordinary (s : Saturated es L R t δ) (hx : x ∈ R++L)
    (hy : y ∈ L) (ne : x ≠ y) (no : ¬adj es x y) (free : deg es y < t) :
    ∃ a ∈ R++L, a ≠ x ∧ a ≠ y ∧ path a x es ∧ (a,y) ∉ es := by
  apply Classical.byContradiction
  intro all
  obtain ⟨hi,hf⟩ := s.last_setup hx (List.mem_append_right R hy) ne no
  have cl : CleanRows (es ++ [(x,y)]) L := by
    intro a b hb diff h
    rcases Quad.path_last.mp h with old|⟨rfl,re⟩
    · exact List.mem_append_left _ (s.setup.hc _ _ hb diff old)
    by_cases e : a = x
    · rw [e]
      exact List.mem_append_right _ List.mem_cons_self
    apply List.mem_append_left
    exact Classical.byContradiction (fun miss => all ⟨a,source_mem s.setup.hi hx re,e,diff,re,miss⟩)
  have lim := s.extension (List.subset_append_left _ _) hi hf cl (by
    intro i h
    by_cases e : i = y
    · subst i
      apply (width_spec s.setup.nd hi h).mpr
      refine ⟨y :: x :: senders y es,?_,by simp only [List.length_cons]; unfold deg at free; omega⟩
      intro a ha
      by_cases eq : a = y
      · simp [eq]
      rcases List.mem_append.mp (cl a y hy eq ha) with before|last
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_senders.mpr before))
      have ax : a = x := congrArg Prod.fst (List.mem_singleton.mp last)
      simp [ax]
    rw [Quad.width_other e]
    exact (width_spec s.setup.nd s.setup.hi h).mpr (s.setup.cap i h))
  simp at lim
  omega

/-- At the first missing predecessor of an ordinary row with slack,
the blocking label must come from a distinguished row. -/
theorem earliest (s : Saturated es L R t δ) (hy : y ∈ L) (free : deg es y < t)
    (gap : ∃ i ∈ L, L.idxOf i < L.idxOf y ∧ (i,y) ∉ es) :
    ∃ i ∈ L, L.idxOf i < L.idxOf y ∧ ¬adj es i y ∧ path y i es.reverse ∧
      (∀ j ∈ L, L.idxOf j < L.idxOf i → (j,y) ∈ es) ∧
      ∃ a ∈ R, (a,i) ∈ es ∧ (a,y) ∉ es := by
  obtain ⟨m,⟨i,hi,rfl,lt,miss⟩,first⟩ := least_of_example
    (fun m => ∃ i ∈ L, L.idxOf i = m ∧ L.idxOf i < L.idxOf y ∧ (i,y) ∉ es)
    (by obtain ⟨i,hi,l,h⟩ := gap; exact ⟨_,i,hi,rfl,l,h⟩)
  have earlier (j) (hj : j ∈ L) (h : L.idxOf j < L.idxOf i) : (j,y) ∈ es :=
    Classical.byContradiction (fun he => first _ h ⟨j,hj,rfl,by omega,he⟩)
  have nd := (List.nodup_append.mp s.setup.nd).2.1
  have ne : i ≠ y := fun e => by rw [e] at lt; omega
  have no : ¬adj es i y := by
    rintro (a | a)
    · exact miss a
    · have := order_lt nd s.setup.ho hy hi ne.symm a
      omega
  have hv := List.mem_append_right R hi
  refine ⟨i,hi,lt,no,s.ordinary_reverse hv hy ne no free,earlier,?_⟩
  obtain ⟨a,ha,ne',_,p,abs⟩ := s.last_ordinary hv hy ne no free
  have ai := s.setup.hc a i hi ne' p
  have ar := (List.mem_append.mp ha).resolve_right (fun al =>
    abs (earlier a al (order_lt nd s.setup.ho al hi ne' ai)))
  exact ⟨a,ar,ai,abs⟩

/-- A padding gap and the distinguished obstruction always coexist at
one ordinary vertex in this extremal history. -/
theorem blocked (s : Saturated es L R t δ)
    (ok : es.length ≤ unitBound (R++L).length (t+1)) :
    ∃ y ∈ L, 0 < pad es R t y ∧
      ∃ i ∈ L, L.idxOf i < L.idxOf y ∧ ¬adj es i y ∧ path y i es.reverse ∧
        (∀ j ∈ L, L.idxOf j < L.idxOf i → (j,y) ∈ es) ∧
        ∃ a ∈ R, (a,i) ∈ es ∧ (a,y) ∉ es := by
  obtain ⟨y,hy,pos,gap⟩ := s.toCritical.pad_gap ok
  exact ⟨y,hy,pos,s.earliest hy (by unfold pad at pos; omega) gap⟩

/-- Under maximality the penalty for safe padding always dominates
the original gap. -/
theorem gap_le_penalty (s : Saturated es L R t δ) :
    (L.map (fun i => min (pad es R t i) (L.idxOf i - ordinary es L i))).sum ≤
      penalty es L R t := by
  have aux (T : List Nat) (sub : T ⊆ L) :
      (T.map (fun i => min (pad es R t i) (L.idxOf i - ordinary es L i))).sum ≤
        penalty es T R t := by
    induction T with
    | nil => simp [penalty]
    | cons i T ih =>
      obtain ⟨hi,rest⟩ := List.cons_subset.mp sub
      unfold penalty
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      refine Nat.add_le_add ?_ (ih rest)
      unfold safePad
      split
      · rename_i all
        by_cases pos : 0 < pad es R t i
        · have sub' : L.take (L.idxOf i) ⊆
              (senders i es).filter (fun j => decide (j ∈ L)) := by
            intro j hj
            have mem := List.mem_of_mem_take hj
            have lt : L.idxOf j < L.idxOf i := by
              obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp hj
              have nd := (List.nodup_append.mp s.setup.nd).2.1
              rw [nd.idxOf_getElem]
              omega
            refine List.mem_filter.mpr ⟨mem_senders.mpr ?_,decide_eq_true mem⟩
            apply Classical.byContradiction
            intro miss
            obtain ⟨_,_,_,_,_,_,a,ar,_,ay⟩ := s.earliest hi (by unfold pad at pos; omega)
              ⟨j,mem,lt,miss⟩
            exact ay (all a ar)
          have nd := (List.nodup_append.mp s.setup.nd).2.1
          have le := (nd.sublist (List.take_sublist _ _)).length_le_of_subset sub'
          rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length_of_mem hi))] at le
          change L.idxOf i ≤ ordinary es L i at le
          omega
        omega
      omega
  exact aux L (List.Subset.refl _)

end Saturated
end RA.Realize
