import RestrictedAddition.Charges
import RestrictedAddition.TripleAverage

namespace RA
open Grouped

variable {es : History} {V L R : List Nat} {h n m k : Nat}

/-- This formulation allows any number of additional ordinary rows to be
distinguished. The threshold h need not bound the actual row widths. -/
theorem overflow_charges (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L) (large : 3 ≤ V.length) :
    ∃ s, Charges es R s ∧ es.length + (R.map s).sum ≤
      unitBound V.length h + rowOverflow V es h + unitBound R.length R.length := by
  obtain ⟨fs,T,t,w,small,sz,⟨tail,eq,no⟩,cost⟩ := pad_any nd hi hf pos p hc
  obtain ⟨M,m⟩ := allocate w
  obtain ⟨c,b⟩ := debit_budget w m (by omega) small
  refine ⟨debit fs T R M,?_,by omega⟩
  rw [eq] at c ⊢
  exact c.prefix (List.nodup_append.mp (p.symm.nodup nd)).1
    (fun i ir => no i (p.subset (List.mem_append_left L ir)))

theorem Grouped.Charges.average {s : Nat → Nat} (c : Charges es R s)
    (nd : R.Nodup) (large : 3 ≤ R.length) :
    R.length * (R.length - 1) + (R.length - 3) * indirect es R ≤
      (R.length - 1) * (R.map s).sum := by
  apply triple_average nd large
  intro A B p len
  have := c.small A B p (by omega)
  rw [len, show unitBound 3 3 = 3 by decide] at this
  exact this

theorem split_exceptions (nd : V.Nodup) (sub : V ⊆ List.range n) (hi : inside V es) :
    ∃ L, (exceptions n es ++ L).Perm V ∧ CleanRows es L := by
  have insideN : inside (List.range n) es := fun e he =>
    ⟨sub (hi e he).1,sub (hi e he).2.1,(hi e he).2.2⟩
  have fixed : Pair.induced es V = es :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true ⟨(hi e he).1,(hi e he).2.1⟩)
  simpa only [fixed] using split_block insideN nd sub

/-- Any strict excess, even after charging overflow, forces integer
constraints and a bound on the number of indirect-only ordered pairs. -/
structure SparseRows (es : History) (R : List Nat) (k : Nat) : Prop where
  four : 4 ≤ R.length
  witness : ∃ s, Charges es R s ∧ (R.map s).sum + k < unitBound R.length R.length
  sparse : (R.length-3) * indirect es R + (R.length-1) * (k+1) ≤
    (R.length-3) * unitBound R.length R.length

theorem sparse_of_charges {s : Nat → Nat} (nd : R.Nodup)
    (c : Charges es R s) (bad : (R.map s).sum + k < unitBound R.length R.length) :
    SparseRows es R k := by
  have four : 4 ≤ R.length := by
    apply Nat.le_of_not_lt
    intro lt
    have full := c.small [] R (List.Perm.refl R) (by omega)
    omega
  refine ⟨four,⟨s,c,bad⟩,?_⟩
  have avg := c.average nd (by omega)
  have limit := Nat.mul_le_mul_left (R.length-1) bad
  have tri := unitBound_identity (Nat.le_refl R.length)
  change (R.length-1) * ((R.map s).sum + k + 1) ≤ _ at limit
  rw [Nat.add_assoc,Nat.mul_add] at limit
  have d : (R.length-1) * unitBound R.length R.length =
      (R.length-3) * unitBound R.length R.length + R.length * (R.length-1) := by
    rw [← tri, show R.length-1 = R.length-3 + 2 by omega, Nat.add_mul, Nat.two_mul]
  omega

theorem sparse_of_overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (bad : unitBound V.length h + rowOverflow V es h + k < es.length) :
    SparseRows es R k := by
  have large : 3 ≤ V.length := Nat.le_of_not_lt fun le => by
    have := overflow_two nd hi hf pos (by omega)
    omega
  obtain ⟨s,c,v⟩ := overflow_charges nd hi hf pos p hc large
  exact sparse_of_charges (List.nodup_append.mp (p.symm.nodup nd)).1 c (by omega)

theorem sparse_critical (hm : 0 < m) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (bad : unitBound n m + k < es.length) :
    ∃ D B, CriticalBlock n m es D B ∧
      SparseRows (Pair.induced es B) (exceptions n (Pair.induced es B)) k := by
  obtain ⟨D,B,b,loss⟩ := critical_find hm hi hf hr bad
  obtain ⟨pos,_,gi,gf,wrong⟩ := overflow_localize hi hf hr b loss
  have nd := (List.nodup_append.mp b.nd).2.1
  have sub : B ⊆ List.range n := fun _ hb => b.sub (List.mem_append.mpr (.inr hb))
  obtain ⟨L,p,hc⟩ := split_block hi nd sub
  exact ⟨D,B,b,sparse_of_overflow nd gi gf (by omega) p hc wrong⟩

end RA
