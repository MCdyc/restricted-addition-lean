import RestrictedAddition.ForwardTest

namespace RA
open Pair Grouped

/-- A recursive certificate on the actual vertex set. A split is allowed
when the number of used crossing pairs is at most the number of labels
from the left side known on the right. It can split a directed cycle. -/
inductive CutProof (n : Nat) : List Nat → History → Prop where
  | small {V g} (le : List.length V ≤ 6) : CutProof n V g
  | enough {V g} (pay : Enough g (exceptions n g)) : CutProof n V g
  | split {V X Y : List Nat} {g : History} (part : (Y++X).Perm V)
      (fee : g.length ≤ (induced g X).length + (induced g Y).length + (X.map (width Y g)).sum)
      (left : CutProof n Y (induced g Y)) (right : CutProof n X (induced g X)) : CutProof n V g

variable {V : List Nat} {es : History} {n m h : Nat}

private theorem induced_on (hi : inside V es) (X : List Nat) : inside X (induced es X) := by
  intro e he
  obtain ⟨e',s⟩ := List.mem_filter.mp he
  exact ⟨(of_decide_eq_true s).1,(of_decide_eq_true s).2,(hi _ e').2.2⟩

theorem overflow_cuts (nd : V.Nodup) (sub : V ⊆ List.range n)
    (hi : inside V es) (hf : fresh es) (pos : 0 < h) (proof : CutProof n V es) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  induction proof generalizing h with
  | @small V g le =>
    by_cases near : V.length ≤ h+2
    · exact overflow_two nd hi hf pos near
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨_,p,c⟩ := split_exceptions nd sub hi
    have := (sparse_of_overflow (k:=0) nd hi hf pos p c bad).four
    have := overflow_exception_cap nd sub hi hf pos
    have := unitBound_identity (n:=V.length) (m:=h) (by omega)
    have b := tri_le_tri (a:=h) (b:=3) (by omega)
    rw [show unitBound 3 3 = 3 by decide] at b
    omega
  | enough pay =>
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨_,p,c⟩ := split_exceptions nd sub hi
    exact (sparse_of_overflow (k:=0) nd hi hf pos p c bad).not_enough pay
  | @split V X Y g part fee _ _ ly lx =>
    obtain ⟨ny,nx,_⟩ := List.nodup_append.mp (part.symm.nodup nd)
    have step (S : List Nat) (t : Nat) :
        rowOverflow S (induced g S) t ≤ rowOverflow S g t :=
      MissingHunt.overflow_mono List.filter_sublist _ _
    apply OneWay.aggregate pos part fee
    · have b := ly ny (fun _ i => sub (part.subset (List.mem_append_left X i)))
        (induced_on hi Y) (hf.sublist List.filter_sublist) pos
      exact Nat.le_trans b (Nat.add_le_add_left (step _ _) _)
    · have b := lx nx (fun _ i => sub (part.subset (List.mem_append_right Y i)))
        (induced_on hi X) (hf.sublist List.filter_sublist)
        (show 0 < max 1 (h-Y.length) by omega)
      exact Nat.le_trans b (Nat.add_le_add_left (step _ _) _)

/-- The condition need only hold on each crossing one-way component. -/
theorem uniform_component_cuts (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es)
    (check : ∀ D B, CriticalBlock n m (forwardOnly es) D B → CutProof n B (induced es B)) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,b,loss⟩ := forward_critical (k:=0) hm hi hf hr bad
  have short := b.short
  exact Nat.not_le_of_lt loss (overflow_cuts (List.nodup_append.mp b.nd).2.1
    (fun _ i => b.sub (List.mem_append_right D i))
    (induced_on hi B) (hf.sublist List.filter_sublist) (by omega) (check D B b))

theorem uniform_cuts (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (proof : CutProof n (List.range n) es) :
    es.length ≤ unitBound n m := by
  have b := overflow_cuts List.nodup_range (List.Subset.refl _) hi hf hm proof
  have each : (List.range n).map (fun i => width (List.range n) es i - m) =
      (List.range n).map (fun _ => 0) := by
    apply List.map_congr_left
    intro i im
    exact Nat.sub_eq_zero_of_le ((width_spec List.nodup_range hi im).mpr (hr i (List.mem_range.mp im)))
  simpa [rowOverflow,each,List.map_const',List.sum_replicate_nat] using b

theorem weighted_cuts {K : Nat} {a : State} (hm : PrefixSize n K a m)
    (hpos : 0 < m) (hs : monoOn n a) (hl : Legal (List.range n) K a es)
    (proof : CutProof (n+(m-1)) (List.range (n+(m-1))) (expanded n m K a es)) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_cuts hpos hi hf (expanded_rows hm hpos hs hl) proof
  have := expanded_cost hm hpos hs es
  omega

end RA
