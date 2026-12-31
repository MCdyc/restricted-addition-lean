import RestrictedAddition.Extension

namespace RA

/-- A finite sufficient test. r is the retained prefix length and m is the
maximum number of entries fitting in the budget on that prefix. -/
def Test (n K : Nat) (b : State) (r m : Nat) : Prop :=
  r ≤ n ∧ m ≤ r ∧ pref b m ≤ K ∧ (m = r ∨ K < pref b (m+1)) ∧
  (m ≤ 3 ∨ r ≤ m+1 ∨
    ∀ i : Fin r, K * projected m K b i.val < (m+1) * b i.val) ∧
  ∀ i : Fin n, r ≤ i.val → cap K b i.val = i.val ∨ K < b (cap K b i.val) + b i.val

instance (n K : Nat) (b : State) (r m : Nat) : Decidable (Test n K b r m) := by
  unfold Test
  infer_instance

/-- This checks a certificate, with no search over operation histories. -/
def check (n K : Nat) (a : State) (r m : Nat) : Bool :=
  decide (Test n K (sortedValues n a) r m)

theorem test_sound {n K r m : Nat} {b : State}
    (hs : monoOn n b) (hc : Test n K b r m) : Optimal n K b := by
  obtain ⟨hr,hm,hp,hn,hor,ht⟩ := hc
  have hb : monoOn r b := fun i j hi hj => hs i j hi (by omega)
  have hm' : PrefixSize r K b m := ⟨hm,hp,hn⟩
  refine optimal_extend hr ?_ (fun i hi hi' => (covered_iff hs hi').mpr (ht ⟨i,hi'⟩ hi))
  by_cases small : m ≤ 3
  · exact optimal_small hm' hb small
  rcases hor.resolve_left small with near | sc
  · cases r with
    | zero => omega
    | succ r =>
      exact optimal_near_full hb (Nat.le_trans (pref_mono _ (show r ≤ m by omega)) hp)
  · exact optimal_scaled hm' (by omega) hb (fun i hi => sc ⟨i,hi⟩)

theorem check_sound {n K r m : Nat} {a : State}
    (hc : check n K a r m = true) : Solved n K a :=
  solved_of_sorted (test_sound (sorted_mono n a) (of_decide_eq_true hc))

/-- A witness attaining L and a universal upper bound on every legal history. -/
def Exact (n K : Nat) (a : State) (L : Nat) : Prop :=
  (∃ es, Legal (List.range n) K a es ∧ es.length = L) ∧
  ∀ es, Legal (List.range n) K a es → es.length ≤ L

theorem exact_of_solved {n K L : Nat} {a : State} (h : Solved n K a)
    (g : greedy n K (sortedValues n a) = L) : Exact n K a L := by
  have e := h.2.1.trans g
  exact ⟨⟨_,h.1,e⟩, fun es hl => Nat.le_trans (h.2.2 es hl) (Nat.le_of_eq e)⟩

def values (xs : List Nat) : State := fun i => xs[i]?.getD 0

theorem certified (xs : List Nat) (K r m L : Nat)
    (hc : check xs.length K (values xs) r m = true)
    (hg : greedy xs.length K (sortedValues xs.length (values xs)) = L) :
    Exact xs.length K (values xs) L :=
  exact_of_solved (check_sound hc) hg

end RA
