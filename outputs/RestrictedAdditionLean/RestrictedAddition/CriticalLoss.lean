import RestrictedAddition.CriticalFind
import RestrictedAddition.AttachBlock
import RestrictedAddition.LocalSetup
import RestrictedAddition.Peak

namespace RA
open Grouped
variable {es g tail : History} {n m k : Nat} {D B R : List Nat}

/-- Restrictions on edges and temporal paths in a block survive removing
a suffix whose senders all lie outside the distinguished set. -/
theorem SharpRows.prefix (s : SharpRows (g++tail) R)
    (no : ∀ i ∈ R, ∀ j, (i,j) ∉ tail) : SharpRows g R := by
  have lost {x y : Nat} (hx : x ∈ R) (h : (x,y) ∉ g) : (x,y) ∉ g++tail :=
    fun e => (List.mem_append.mp e).elim h (no x hx y)
  have sub : g.Sublist (g++tail) := List.sublist_append_left _ _
  have source {x : Nat} (h : Exposed g R x) : Exposed (g++tail) R x := by
    obtain ⟨hx,v,hv,ne,path,miss⟩ := h
    exact ⟨hx,v,hv,ne,pathMono sub path,lost hx miss⟩
  obtain ⟨u,hu,unique,avoid⟩ := s.peak
  obtain ⟨T,p,ho⟩ := s.ordered
  refine ⟨⟨⟨T,p,ho.imp (fun h e => h (sub.subset e))⟩,
    ⟨u,hu,fun _ e => unique _ (source e)⟩,?_⟩,u,hu,fun _ e => unique _ (source e),?_⟩
  · rintro a ha b hb c hc ⟨ac,bc,miss,l,r,eq,h⟩
    apply s.closed a ha b hb c hc
    refine ⟨ac,bc,lost ha miss,l,r++tail,?_,pathMono (List.sublist_append_left _ _) h⟩
    rw [eq,List.append_assoc,List.cons_append]
  · intro a ha b hb c hc ab bc ac
    exact avoid a ha b hb c hc (sub.subset ab) (sub.subset bc) (sub.subset ac)

/-- The error is paid by a single whole component, measured on its own
induced history. k is the proposed additive allowance above the target. -/
structure CriticalLoss (m k : Nat) (g : History) (R : List Nat) : Prop where
  many : 3 ≤ R.length
  gap : k < unitBound (R.length-1) (R.length-1)
  incomplete : R.length = 3 → ¬CompletePairs g R
  tight : R.length ≤ m → unitBound (R.length-1) (R.length-1) ≤ k+1 → SharpRows g R

theorem critical_loss_at (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m + k < es.length) :
    ∃ D B, CriticalBlock n m es D B ∧
      unitBound (D++B).length m + k < ((D++B).map (deg es)).sum ∧
      CriticalLoss m k (Pair.induced es B) (exceptions n (Pair.induced es B)) := by
  have large : 3 < m := Nat.lt_of_not_ge fun h => by
    have := small_rows_three hm h hi hf hr
    omega
  obtain ⟨D,B,b,violate⟩ := critical_find hm hi hf hr bad
  have bs : B ⊆ List.range n := fun _ h => b.sub (List.mem_append.mpr (.inr h))
  let g := Pair.induced es B
  let R := exceptions n g
  obtain ⟨L,p,hc⟩ := split_block hi (List.nodup_append.mp b.nd).2.1 bs
  obtain ⟨fs,fi,ff,fr,pm,fc,⟨tail,eq,no⟩,cost⟩ := attach_block hi hf hr b p hc
  have loss : unitBound (D++B).length m + k < ((D++B).map (deg fs)).sum :=
    Nat.lt_of_lt_of_le violate cost
  obtain ⟨T,w,_,len,sz⟩ := local_setup hm fi ff fr b.nd pm fc
  have small : R.length ≤ m → R.length ≤ m-1+1 := by omega
  have gap : k < unitBound (R.length-1) (R.length-1) := by
    by_cases sm : R.length ≤ m
    · have bound := (sharp_setup w (small sm)).1
      rw [Nat.sub_add_cancel hm, ← sz, ← len] at bound
      exact Nat.lt_of_add_lt_add_left (Nat.lt_of_lt_of_le loss bound)
    · have old := uniform_gap hm hi hf hr
      exact Nat.lt_of_lt_of_le (show k < unitBound (m-1) (m-1) by omega)
        (tri_le_tri (by omega))
  have many : 3 ≤ R.length := by
    apply Nat.le_of_not_lt
    intro h
    have bound := tri_le_tri (a:=R.length-1) (b:=1) (by omega)
    rw [show unitBound 1 1 = 0 from rfl] at bound
    omega
  refine ⟨D,B,b,violate,many,gap,?_,?_⟩
  · intro three full
    have sub : g.Sublist fs := by rw [eq]; exact List.sublist_append_left _ _
    have bound := local_complete hm fi ff fr b.nd pm fc three (by omega)
      (fun a ha c hc ne => (full a ha c hc ne).imp (fun e => sub.subset e) (fun e => sub.subset e))
    omega
  · intro sm sharp
    have nonempty : R ≠ [] := fun h => by simp [h] at many
    have forced := (sharp_setup w (small sm)).2 nonempty (by
      rw [Nat.sub_add_cancel hm, ← sz, ← len]
      have := Nat.add_le_add_left sharp (unitBound (D++B).length m)
      exact Nat.le_trans this (by omega))
    have peak := sharp_rows w forced
    rw [eq] at peak
    exact peak.prefix (fun i h => no i (internal_exceptions hi h).1)

theorem critical_loss (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m + k < es.length) :
    ∃ D B, CriticalBlock n m es D B ∧
      CriticalLoss m k (Pair.induced es B) (exceptions n (Pair.induced es B)) := by
  obtain ⟨D,B,b,_,h⟩ := critical_loss_at hm hi hf hr bad
  exact ⟨D,B,b,h⟩

/-- The global error depends on the largest relevant internal count,
not on the sum of the numbers of exceptions in all components. -/
theorem uniform_component_gap {r : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (limit : ∀ D B, CriticalBlock n m es D B → (exceptions n (Pair.induced es B)).length ≤ r) :
    es.length ≤ unitBound n m + unitBound (r-1) (r-1) := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,crit,h⟩ := critical_loss hm hi hf hr bad
  exact Nat.not_le_of_lt h.gap (tri_le_tri (Nat.sub_le_sub_right (limit D B crit) 1))

def GoodBlock (m : Nat) (g : History) (R : List Nat) : Prop :=
  R.length ≤ 2 ∨ (R.length = 3 ∧ (CompletePairs g R ∨ ¬SharpRows g R ∨ m ≤ 3))

/-- Each whole component may have up to three internal exceptions,
with all pairs used in the case of three. -/
theorem uniform_complete_components (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es)
    (ok : ∀ D B, CriticalBlock n m es D B →
      GoodBlock m (Pair.induced es B) (exceptions n (Pair.induced es B))) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨D,B,crit,h⟩ := critical_loss (k:=0) hm hi hf hr bad
  have many := h.many
  rcases ok D B crit with low | ⟨three,full | fail | small⟩
  · omega
  · exact h.incomplete three full
  · have large : 3 < m := Nat.lt_of_not_ge fun sm =>
      Nat.not_le_of_lt bad (small_rows_three hm sm hi hf hr)
    exact fail (h.tight (by omega) (by rw [three]; decide))
  · exact Nat.not_le_of_lt bad (small_rows_three hm small hi hf hr)

end RA
