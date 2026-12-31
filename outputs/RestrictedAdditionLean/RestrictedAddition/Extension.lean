import RestrictedAddition.Input

namespace RA

/-- Dropping operations never makes the remaining additions more expensive. -/
theorem safe_sublist {es fs : History} {a b : State} {K : Nat}
    (sub : fs.Sublist es) (hl : safe K a es) (hle : ∀ i, b i ≤ a i) :
    safe K b fs := by
  induction sub generalizing a b with
  | slnil => trivial
  | cons e sub ih =>
    apply ih hl.2
    intro i
    exact Nat.le_trans (hle i) (run_above a [_] i)
  | cons_cons e sub ih =>
    exact ⟨Nat.le_trans (Nat.add_le_add (hle _) (hle _)) hl.1,
      ih hl.2 (fun i => by
        simp only [step]
        split
        · exact Nat.add_le_add (hle _) (hle _)
        · exact hle _)⟩

theorem initial_pair {es : History} {K : Nat} {a : State} (h : safe K a es)
    {e : Edge} (he : e ∈ es) : a e.1 + a e.2 ≤ K := by
  have h1 : safe K a [e] :=
    safe_sublist (List.singleton_sublist.mpr he) h (fun _ => Nat.le_refl _)
  exact h1.1

def touches (v : Nat) (e : Edge) : Bool := decide (e.1 = v ∨ e.2 = v)

def other (v : Nat) (e : Edge) : Nat := if e.1 = v then e.2 else e.1

def incident (v : Nat) (es : History) : List Nat :=
  (es.filter (touches v)).map (other v)

theorem incident_nodup {v : Nat} {es : History} (hf : fresh es) : (incident v es).Nodup := by
  unfold incident
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_filter]
  apply List.Pairwise.imp _ hf
  rintro ⟨x,y⟩ ⟨z,w⟩ ⟨ne,sw⟩
  simp only [other, touches, decide_eq_true_eq, Prod.swap_prod_mk, ne_eq, Prod.mk.injEq] at *
  rintro (a|a) (b|b) <;> (repeat' split) <;> omega

def without (v : Nat) (es : History) : History := es.filter fun e => !(touches v e)

theorem incident_add (v : Nat) (es : History) :
    (without v es).length + (incident v es).length = es.length := by
  unfold without incident
  rw [List.length_map]
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : touches v e <;> simp [h] <;> omega

theorem without_legal {n K : Nat} {a : State} {es : History}
    (h : Legal (List.range (n+1)) K a es) :
    Legal (List.range n) K a (without n es) := by
  have sub : (without n es).Sublist es := List.filter_sublist
  refine ⟨?_, List.Pairwise.sublist sub h.2.1, safe_sublist sub h.2.2 (fun _ => Nat.le_refl _)⟩
  intro e he
  obtain ⟨hm, hn⟩ := List.mem_filter.mp he
  obtain ⟨h₁,h₂,h₃⟩ := h.1 e hm
  simp [touches] at hn
  simp only [List.mem_range] at h₁ h₂ ⊢
  exact ⟨by omega,by omega,h₃⟩

/-- Every earlier vertex that can ever interact with i is in its greedy prefix. -/
def CoveredAt (K : Nat) (a : State) (i : Nat) : Prop :=
  ∀ j, j < i → a j + a i ≤ K → j < cap K a i

theorem incident_le_cap {n K : Nat} {a : State} {es : History}
    (h : Legal (List.range (n+1)) K a es) (hc : CoveredAt K a n) :
    (incident n es).length ≤ cap K a n := by
  have sub : incident n es ⊆ List.range (cap K a n) := by
    intro i hi
    obtain ⟨⟨x,y⟩,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hm,hn⟩ := List.mem_filter.mp he
    obtain ⟨h₁,h₂,h₃⟩ := h.1 _ hm
    have h₄ := initial_pair h.2.2 hm
    simp only [touches,decide_eq_true_eq,List.mem_range,other] at *
    rcases hn with rfl | rfl <;> apply hc <;> split <;> omega
  have bound := (incident_nodup h.2.1).length_le_of_subset sub
  simpa using bound

theorem optimal_extend_one {n K : Nat} {a : State}
    (h : Optimal n K a) (hc : CoveredAt K a n) : Optimal (n+1) K a := by
  apply optimal_of_bound
  intro es hl
  have b := h.2.2 _ (without_legal hl)
  have d := incident_le_cap hl hc
  have c := incident_add n es
  have eq : greedy (n+1) K a = greedy n K a + cap K a n := by
    simp [greedy,List.range_succ,List.sum_append]
  omega

/-- The tail can be added one vertex at a time, even when the new edges
are interleaved with the old ones or change direction. -/
theorem optimal_extend {r n K : Nat} {a : State} (hr : r ≤ n)
    (h : Optimal r K a) (hc : ∀ i, r ≤ i → i < n → CoveredAt K a i) : Optimal n K a := by
  induction hr with
  | refl => exact h
  | step hle ih =>
    exact optimal_extend_one (ih (fun i hi ht => hc i hi (by omega)))
      (hc _ hle (Nat.lt_succ_self _))

theorem covered_iff {K n i : Nat} {a : State} (hs : monoOn n a) (hi : i < n) :
    CoveredAt K a i ↔ cap K a i = i ∨ K < a (cap K a i) + a i := by
  have := cap_le K a i
  constructor
  · intro h
    by_cases h' : cap K a i = i
    · exact .inl h'
    · right
      apply Nat.lt_of_not_ge
      intro b
      have := h _ (by omega) b
      omega
  · intro h j hj hb
    by_cases t : cap K a i ≤ j
    · have := hs _ _ t (by omega)
      omega
    · omega

theorem optimal_active {r n K : Nat} {a : State} (hs : monoOn n a) (hr : r ≤ n)
    (h : Optimal r K a) (hinactive : r < n → K < a 0 + a r) : Optimal n K a := by
  apply optimal_extend hr h
  intro i hi hi' j hj hb
  have := hinactive (by omega)
  have := hs r i hi hi'
  have h₀ := hs 0 j (Nat.zero_le j) (by omega)
  omega

end RA
