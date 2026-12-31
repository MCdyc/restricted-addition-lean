import RestrictedAddition.Greedy

/-!
Sorting a labelled input is a change of coordinates. We sort the indices
and keep the inverse permutation so that ties cause no ambiguity.
-/
namespace RA

/-- The two maps are mutually inverse on indices 0 through n-1.
Their behavior outside the input is irrelevant. -/
structure Reindex (n : Nat) (f g : Nat → Nat) : Prop where
  to_lt : ∀ i, i < n → f i < n
  back_lt : ∀ i, i < n → g i < n
  left : ∀ i, i < n → g (f i) = i
  right : ∀ i, i < n → f (g i) = i

theorem Reindex.symm {n : Nat} {f g : Nat → Nat} (hf : Reindex n f g) :
    Reindex n g f := ⟨hf.back_lt, hf.to_lt, hf.right, hf.left⟩

private theorem Reindex.inj {n : Nat} {f g : Nat → Nat} (hf : Reindex n f g)
    {x y : Nat} (hx : x < n) (hy : y < n) (heq : f x = f y) :
    x = y := by
  rw [← hf.left x hx, heq, hf.left y hy]

private theorem safe_relabel {n K : Nat} {f g : Nat → Nat} {a b : State} {es : History}
    (hf : Reindex n f g) (hb : ∀ i, i < n → b i = a (f i))
    (hin : inside (List.range n) es) (hs : safe K b es) :
    safe K a (es.map (fun e => (f e.1, f e.2))) := by
  induction es generalizing a b with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨hx, hy, _⟩ := hin e (by simp)
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    obtain ⟨h, ht⟩ := hs
    refine ⟨?_, ih ?_ (fun u hu => hin u (List.mem_cons_of_mem _ hu)) ht⟩
    · rw [hb _ hx', hb _ hy'] at h
      exact h
    · intro i hi
      by_cases he : i = e.2
      · subst i
        simp [step, hb _ hx', hb _ hy']
      · have hne : f i ≠ f e.2 := fun h => he (hf.inj hi hy' h)
        simp [step, he, hne, hb _ hi]

/-- Transfer a legal history from the reindexed input b to the original input a. -/
theorem legal_relabel {n K : Nat} {f g : Nat → Nat} {a b : State} {es : History}
    (hf : Reindex n f g) (hb : ∀ i, i < n → b i = a (f i))
    (hl : Legal (List.range n) K b es) :
    Legal (List.range n) K a (es.map (fun e => (f e.1, f e.2))) := by
  obtain ⟨hin, hfr, hs⟩ := hl
  refine ⟨?_, ?_, safe_relabel hf hb hin hs⟩
  · intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨hx, hy, hne⟩ := hin u hu
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    exact ⟨List.mem_range.mpr (hf.to_lt _ hx'), List.mem_range.mpr (hf.to_lt _ hy'),
      fun he => hne (hf.inj hx' hy' he)⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hfr
    intro x y hx hy hp
    have hx₁ := List.mem_range.mp (hin x hx).1
    have hx₂ := List.mem_range.mp (hin x hx).2.1
    have hy₁ := List.mem_range.mp (hin y hy).1
    have hy₂ := List.mem_range.mp (hin y hy).2.1
    constructor
    · intro he
      exact hp.1 (Prod.ext (hf.inj hx₁ hy₁ (congrArg Prod.fst he))
        (hf.inj hx₂ hy₂ (congrArg Prod.snd he)))
    · intro he
      exact hp.2 (Prod.ext (hf.inj hx₁ hy₂ (congrArg Prod.fst he))
        (hf.inj hx₂ hy₁ (congrArg Prod.snd he)))

/-- Relabelling preserves every attainable number of operations. -/
theorem relabel_iff {n K : Nat} {f g : Nat → Nat} {a b : State}
    (hf : Reindex n f g) (hb : ∀ i, i < n → b i = a (f i)) (L : Nat) :
    (∃ es, Legal (List.range n) K a es ∧ es.length = L) ↔
    (∃ es, Legal (List.range n) K b es ∧ es.length = L) := by
  constructor
  · rintro ⟨es, hl, hlen⟩
    have ha : ∀ i, i < n → a i = b (g i) := by
      intro i hi
      rw [hb _ (hf.back_lt _ hi), hf.right _ hi]
    exact ⟨_, legal_relabel hf.symm ha hl, by simpa using hlen⟩
  · rintro ⟨es, hl, hlen⟩
    exact ⟨_, legal_relabel hf hb hl, by simpa using hlen⟩

/-- Structural recursion lets the kernel evaluate small examples directly. -/
def place (a : State) (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if a i ≤ a j then i :: j :: js else j :: place a i js

def orderByValue (a : State) : List Nat → List Nat
  | [] => []
  | i :: is => place a i (orderByValue a is)

private theorem place_perm (a : State) (i : Nat) (xs : List Nat) :
    (place a i xs).Perm (i :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    · exact (ih.cons j).trans (List.Perm.swap i j js)

private theorem order_perm (a : State) (xs : List Nat) :
    (orderByValue a xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons i is ih => exact (place_perm a i _).trans (ih.cons i)

private theorem place_ordered (a : State) (i : Nat) {xs : List Nat}
    (h : xs.Pairwise (fun j k => a j ≤ a k)) :
    (place a i xs).Pairwise (fun j k => a j ≤ a k) := by
  induction xs with
  | nil => simp [place]
  | cons j js ih =>
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · next le =>
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | h'
      · exact le
      · exact Nat.le_trans le (ht _ h')
    · next gt =>
      refine List.pairwise_cons.mpr ⟨?_,ih hs⟩
      intro k hk
      rcases List.mem_cons.mp ((place_perm a i js).mem_iff.mp hk) with rfl | h'
      · omega
      · exact ht _ h'

private theorem ordered (a : State) (xs : List Nat) :
    (orderByValue a xs).Pairwise (fun j k => a j ≤ a k) := by
  induction xs with
  | nil => simp [orderByValue]
  | cons i is ih => exact place_ordered a i ih

/-- Sorted positions hold original indices, including repeated weights. -/
def sortedIndices (n : Nat) (a : State) : List Nat :=
  orderByValue a (List.range n)

def sortIndex (n : Nat) (a : State) (i : Nat) : Nat :=
  (sortedIndices n a)[i]?.getD 0

def backIndex (n : Nat) (a : State) (i : Nat) : Nat :=
  (sortedIndices n a).idxOf i

def sortedValues (n : Nat) (a : State) : State := fun i => a (sortIndex n a i)

theorem sorted_perm (n : Nat) (a : State) :
    (sortedIndices n a).Perm (List.range n) :=
  order_perm _ _

theorem sorted_reindex (n : Nat) (a : State) :
    Reindex n (sortIndex n a) (backIndex n a) := by
  have hp := sorted_perm n a
  have hn := hp.symm.nodup List.nodup_range
  have hlen : (sortedIndices n a).length = n := hp.length_eq.trans List.length_range
  have hmem : ∀ i, i < n → i ∈ sortedIndices n a :=
    fun i hi => hp.mem_iff.mpr (List.mem_range.mpr hi)
  constructor
  · intro i hi
    have h : i < (sortedIndices n a).length := by omega
    simp only [sortIndex, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem h))
  · intro i hi
    have h := List.idxOf_lt_length_iff.mpr (hmem i hi)
    rw [hlen] at h
    exact h
  · intro i hi
    have h : i < (sortedIndices n a).length := by omega
    simp only [sortIndex, backIndex, List.getElem?_eq_getElem h, Option.getD_some]
    exact hn.idxOf_getElem i h
  · intro i hi
    have h := List.idxOf_lt_length_iff.mpr (hmem i hi)
    simp only [sortIndex, backIndex, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_idxOf h

theorem sorted_mono (n : Nat) (a : State) :
    monoOn n (sortedValues n a) := by
  have hp := ordered a (List.range n)
  have hlen : (sortedIndices n a).length = n := (sorted_perm n a).length_eq.trans List.length_range
  intro i j hij hj
  by_cases h : i = j
  · subst i
    exact Nat.le_refl _
  have hi' : i < (sortedIndices n a).length := by omega
  have hj' : j < (sortedIndices n a).length := by omega
  simp only [sortedValues, sortIndex, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.getD_some]
  exact List.pairwise_iff_getElem.mp hp i j hi' hj' (by omega)

theorem sorted_iff (n K L : Nat) (a : State) :
    (∃ es, Legal (List.range n) K a es ∧ es.length = L) ↔
    (∃ es, Legal (List.range n) K (sortedValues n a) es ∧ es.length = L) :=
  relabel_iff (sorted_reindex n a) (fun _ _ => rfl) L

/-- The prefix plan written in the input's original coordinates. -/
def unsortedPlan (n K : Nat) (a : State) : History :=
  (plan n K (sortedValues n a)).map
    (fun e => (sortIndex n a e.1, sortIndex n a e.2))

theorem unsortedPlan_legal (n K : Nat) (a : State) :
    Legal (List.range n) K a (unsortedPlan n K a) :=
  legal_relabel (sorted_reindex n a) (fun _ _ => rfl)
    (plan_legal n K (sortedValues n a))

theorem unsortedPlan_length (n K : Nat) (a : State) :
    (unsortedPlan n K a).length = greedy n K (sortedValues n a) := by
  rw [unsortedPlan, List.length_map, plan_length]

end RA
