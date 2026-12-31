import RestrictedAddition.GateReverse

namespace RA
open Grouped Gate
variable {n m : Nat} {es : History}

/-- No cyclic triple can remain unless exactly one *ordered* pair
transmits a label in time without its own direct edge. The forced
cycle is on contacts and need not consist of actual operations. -/
def HardTriple (n : Nat) (B : List Nat) (g : History) : Prop :=
  let R := exceptions n g
  SingleHidden g R ∧ ∃ L, (R++L).Perm B ∧ CleanRows g L ∧ ReverseCycle g L R

theorem missing_core_of_violation (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m < es.length) :
    ∃ D B h, CriticalBlock n m es D B ∧
      StrongCore n B (Pair.induced es B) h ∧
      ((exceptions n (Pair.induced es B)).length = 3 → HardTriple n B (Pair.induced es B)) ∧
      unitBound B.length h + rowOverflow B (Pair.induced es B) h <
        (Pair.induced es B).length := by
  obtain ⟨D,B,h,b,loss,c,wrong⟩ := strong_core_at hm hi hf hr bad
  refine ⟨D,B,h,b,c,?_,wrong⟩
  intro three
  have large : 3 < m := Nat.lt_of_not_ge fun sm =>
    Nat.not_le_of_lt bad (small_rows_three hm sm hi hf hr)
  obtain ⟨L,p,hc⟩ := split_block hi c.nd c.sub
  have sl : (Pair.induced es B).Sublist es := List.filter_sublist
  have gr : ∀ i ∈ B, ∃ S : List Nat, (∀ x, path x i (Pair.induced es B) → x ∈ S) ∧
      S.length ≤ m := by
    intro i mem
    obtain ⟨S,cover,le⟩ := hr i (List.mem_range.mp (c.sub mem))
    exact ⟨S,fun x hx => cover x (pathMono sl hx),le⟩
  obtain ⟨T,w,perm,_,_⟩ := local_setup hm c.hi c.hf gr c.nd p hc
  have pm := (perm.append_left _).trans p
  have no := critical_uncovered hi hf hr (by omega) b loss pm w.hc three
  have single := single_hidden (List.nodup_append.mp w.nd).1 three (c.triple three).2 no
  have against := critical_not_along hi hf hr (by omega) b loss pm w.hc
  exact ⟨single,T,pm,w.hc,reverse_cycle w three single (fun h => no (.inr (.inl h))) against⟩

/-- Open. For four or more exceptional rows the original StrongCore
conditions remain in force. -/
def RemainingMissing : Prop :=
  ∀ n B g h, StrongCore n B g h →
    ((exceptions n g).length = 3 → HardTriple n B g) →
    g.length ≤ unitBound B.length h + rowOverflow B g h

theorem uniform_iff_remaining_missing : UniformSet ↔ RemainingMissing := by
  constructor
  · intro u n B g h c _
    exact overflow_of_uniform u c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large)
  · intro rem n m g hm hi hf hr
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨_,B,h,_,c,q,wrong⟩ := missing_core_of_violation hm hi hf hr bad
    exact Nat.not_le_of_lt wrong (rem n B _ h c q)

theorem positive_of_remaining_missing (r : RemainingMissing) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_remaining_missing.mpr r)

/-- A better legal plan in the original order would yield a violation
of the single-component inequality in the expanded history. -/
theorem input_missing_core {K : Nat} {a : State}
    (hl : Legal (List.range n) K a es)
    (bad : (unsortedPlan n K a).length < es.length) :
    ∃ fs m D B h, Legal (List.range n) K (sortedValues n a) fs ∧ fs.length = es.length ∧
      Obstruction n m K (sortedValues n a) fs ∧
      let g := expanded n m K (sortedValues n a) fs
      CriticalBlock (n+(m-1)) m g D B ∧
      StrongCore (n+(m-1)) B (Pair.induced g B) h ∧
      ((exceptions (n+(m-1)) (Pair.induced g B)).length = 3 →
        HardTriple (n+(m-1)) B (Pair.induced g B)) ∧
      unitBound B.length h + rowOverflow B (Pair.induced g B) h <
        (Pair.induced g B).length := by
  obtain ⟨fs,m,hf,len,o⟩ := input_counterexample hl bad
  have := o.large_prefix
  obtain ⟨D,B,h,b,c,q,wrong⟩ := missing_core_of_violation (by omega) o.in_range
    o.unique_pairs o.small_support o.violates_uniform
  exact ⟨fs,m,D,B,h,hf,len,o,b,c,q,wrong⟩

theorem weighted_gate_components {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es)
    (ok : ∀ D B, CriticalBlock (n+(m-1)) m (expanded n m K a es) D B →
      let g := Pair.induced (expanded n m K a es) B
      BlockCovered (n+(m-1)) m B g) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_gate_components hpos hi hf (expanded_rows hm hpos hs hl) ok
  have := expanded_cost hm hpos hs es
  omega



theorem uniform_clear_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (ok : ∀ D B, CriticalBlock n m es D B →
      let g := Pair.induced es B
      let R := exceptions n g
      R.length ≤ 2 ∨ (R.length = 3 ∧ Clear g R)) :
    es.length ≤ unitBound n m := by
  apply uniform_gate_components hm hi hf hr
  intro D B b
  rcases ok D B b with small | ⟨three,cl⟩
  · exact .inl (.inl small)
  · have sub : B ⊆ List.range n := fun _ hb => b.sub (List.mem_append.mpr (.inr hb))
    obtain ⟨L,p,hc⟩ := split_block hi (List.nodup_append.mp b.nd).2.1 sub
    exact .inr ⟨three,L,p,hc,.inl cl⟩


/-- Direct conditional bound on the entire history with three exceptions.
A candidate must survive the reverse-cycle test on an ordinary ordering. -/
theorem uniform_no_reverse {L R : List Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3)
    (ok : ∀ T : List Nat, T.Perm L → ¬ReverseCycle es T R) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨T,w,perm,_,_⟩ := setup_for hm hi hf hr p hc
  have pm := (perm.append_left _).trans p
  have no : ¬Covered es T R := fun h =>
    Nat.not_le_of_lt bad (uniform_covered hm hi hf hr pm w.hc three h)
  have sharp := (three_obstruction hm hi hf hr p hc three bad).sharp
  have single := single_hidden (List.nodup_append.mp w.nd).1 three sharp no
  exact ok T perm (reverse_cycle w three single (fun h => no (.inr (.inl h)))
    fun h => Nat.not_le_of_lt bad (uniform_along hm hi hf hr pm w.hc h))

theorem uniform_one_flexible {L R : List Nat} {i : Nat} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (p : (R++L).Perm (List.range n)) (hc : CleanRows es L) (three : R.length = 3)
    (il : i ∈ L) (flex : Flexible es R (m-1) i) : es.length ≤ unitBound n m :=
  Nat.le_of_not_lt fun bad => no_flex_of_single hm hi hf hr p hc three bad i il flex

/-- A component-wise criterion expressed using only labels, internal
edges and contact gaps. -/
theorem uniform_no_hard_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (ok : ∀ D B, CriticalBlock n m es D B →
      let g := Pair.induced es B
      let R := exceptions n g
      R.length ≤ 3 ∧ (R.length = 3 → ¬ HardTriple n B g)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,h,b,c,q,_⟩ := missing_core_of_violation hm hi hf hr bad
  obtain ⟨few,no⟩ := ok D B b
  have three := Nat.le_antisymm few c.many
  exact no three (q three)

end RA
