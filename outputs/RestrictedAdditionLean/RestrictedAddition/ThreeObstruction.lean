import RestrictedAddition.Overflow
import RestrictedAddition.TriExample

namespace RA
open Grouped

variable {es : History} {n m : Nat} {L R : List Nat}

/-- Necessary conditions for any violation with three distinguished rows. -/
structure ThreeObstruction (es : History) (L R : List Nat) (t : Nat) : Prop where
  sharp : SharpRows es R
  incomplete : ¬CompletePairs es R
  flex : ∀ i ∈ L, Flexible es R t i →
    (∀ x, ¬Exposed es R x) ∧ (∀ j ∈ L, Flexible es R t j → j = i) ∧
      room es R t i + 1 = R.length - sends es R i

theorem three_obstruction (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) (bad : unitBound n m < es.length) :
    ThreeObstruction es L R (m-1) := by
  have large : 3 < m := Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt bad (small_rows_three hm h hi hf hr)
  obtain ⟨T,w,perm,len,sz⟩ := setup_for hm hi hf hr p hc
  have nonempty : R ≠ [] := fun h => by simp [h] at three
  have forced := (sharp_setup w (by omega)).2 nonempty (by
    rw [Nat.sub_add_cancel hm,←sz,←len,three]
    exact bad)
  refine ⟨sharp_rows w forced, fun full =>
    Nat.not_le_of_lt bad (uniform_three_complete hm hi hf hr p hc three full),?_⟩
  intro i h flex
  obtain ⟨no,unique,eq⟩ := flex_limits w forced (perm.symm.subset h) flex
  exact ⟨no,fun _ j => unique _ (perm.symm.subset j),eq⟩

theorem uniform_two_flexible {i j : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) (il : i ∈ L) (jl : j ∈ L)
    (fi : Flexible es R (m-1) i) (fj : Flexible es R (m-1) j) (ne : i ≠ j) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  exact ne (((three_obstruction hm hi hf hr p hc three bad).flex j jl fj).2.1 i il fi)

theorem uniform_exposed_flexible {i x : Nat} (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (p : (R++L).Perm (List.range n))
    (hc : CleanRows es L) (three : R.length = 3) (il : i ∈ L)
    (fi : Flexible es R (m-1) i) (ex : Exposed es R x) :
    es.length ≤ unitBound n m := by
  apply Nat.le_of_not_lt
  intro bad
  exact ((three_obstruction hm hi hf hr p hc three bad).flex i il fi).1 x ex

/-- The three exceptional vertices in the tight example are in the same
component. The abstract theorem applies with no case split on operation order. -/
theorem TriExample.by_complete : InternalTriple 7 TriExample.cycle ∧
    TriExample.cycle.length ≤ unitBound 7 4 := by
  obtain ⟨hi,hf,hr,ex,ab,bc,ca,_⟩ := TriExample.cycle_verified
  refine ⟨TriExample.cycle_internal,
    uniform_complete_exceptions (by decide) hi hf hr (by rw [ex]; rfl) ?_⟩
  rw [ex]
  intro x hx y hy ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | exact Or.inl ab | exact Or.inl bc | exact Or.inl ca |
      exact Or.inr ab | exact Or.inr bc | exact Or.inr ca

theorem weighted_allocation {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es) :
    let r := (exceptions (n+(m-1)) (expanded n m K a es)).length
    es.length ≤ greedy n K a + unitBound (r-1) (r-1) := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_allocation hpos hi hf (expanded_rows hm hpos hs hl)
  have := expanded_cost hm hpos hs es
  dsimp only at *
  omega

theorem weighted_complete_components {K : Nat} {a : State}
    (hm : PrefixSize n K a m) (hpos : 0 < m) (hs : monoOn n a)
    (hl : Legal (List.range n) K a es)
    (ok : ∀ D B, CriticalBlock (n+(m-1)) m (expanded n m K a es) D B →
      let g := Pair.induced (expanded n m K a es) B
      GoodBlock m g (exceptions (n+(m-1)) g)) :
    es.length ≤ greedy n K a := by
  obtain ⟨hi,hf⟩ := expanded_structure (K:=K) (a:=a) hm.1 hl.1 hl.2.1
  have b := uniform_complete_components hpos hi hf (expanded_rows hm hpos hs hl) ok
  have := expanded_cost hm hpos hs es
  omega

end RA
