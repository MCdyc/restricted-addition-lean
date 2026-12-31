import RestrictedAddition.Greedy
import RestrictedAddition.CutCount
import RestrictedAddition.CutLoss
import RestrictedAddition.Pivot

namespace RA

private theorem plusOne (f : Nat → Nat) (xs : List Nat) :
    (xs.map (fun i => f i + 1)).sum = (xs.map f).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; omega

theorem bound_step (n k : Nat) :
    unitBound (n+1) (k+2) = unitBound n (k+1) + n := by
  unfold unitBound
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  have e : (fun i => min i (k+2-1)) ∘ Nat.succ =
      fun i => min i (k+1-1) + 1 := by funext i; simp
  rw [e, plusOne, List.length_range]
  simp

theorem run_above (a : State) (es : History) (i : Nat) : a i ≤ run a es i := by
  induction es generalizing a with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    apply Nat.le_trans _ (ih (step a e))
    simp only [step]
    split
    · next h => subst i; omega
    · exact Nat.le_refl _

theorem run_unreceived {es : History} {i : Nat} (a : State)
    (h : ¬ Received i es) : run a es i = a i := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    have he : i ≠ e.2 := fun q => h ⟨e,by simp,q.symm⟩
    have hr : ¬ Received i es := fun ⟨f,hf,p⟩ => h ⟨f,List.mem_cons_of_mem e hf,p⟩
    change run (step a e) es i = _
    rw [ih _ hr]
    simp [step,he]

theorem safe_run {K : Nat} {es : History} {a : State} (h : safe K a es)
    (i : Nat) (hi : a i ≤ K) : run a es i ≤ K := by
  induction es generalizing a with
  | nil => exact hi
  | cons e es ih =>
    rw [safe] at h
    apply ih h.2
    simp only [step]
    split
    · exact h.1
    · exact hi

private theorem sum_le (V : List Nat) {a b : State}
    (h : ∀ i ∈ V, a i ≤ b i) : (V.map a).sum ≤ (V.map b).sum := by
  induction V with
  | nil => simp
  | cons x V ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

private theorem tally_step {V : List Nat} {a : State} {e : Edge}
    (he : e.2 ∈ V) (ha : ∀ i, 0 < a i) :
    (V.map (fun i => a i - 1)).sum + 1 ≤
    (V.map (fun i => step a e i - 1)).sum := by
  have h := List.perm_cons_erase he
  rw [(h.map (fun i => a i - 1)).sum_nat,(h.map (fun i => step a e i - 1)).sum_nat]
  simp only [List.map_cons,List.sum_cons]
  have hrest : ((V.erase e.2).map (fun i => a i - 1)).sum ≤
      ((V.erase e.2).map (fun i => step a e i - 1)).sum := by
    apply sum_le
    intro i _
    simp only [step]
    split
    · next h => subst i; omega
    · exact Nat.le_refl _
  have hg : a e.2 - 1 + 1 ≤ step a e e.2 - 1 := by
    have := ha e.1
    have := ha e.2
    simp [step]
    omega
  omega

private theorem tally_all {V : List Nat} {es : History} {a : State}
    (hi : inside V es) (ha : ∀ i, 0 < a i) :
    es.length + (V.map (fun i => a i - 1)).sum ≤
    (V.map (fun i => run a es i - 1)).sum := by
  induction es generalizing a with
  | nil => simp [run]
  | cons e es ih =>
    have g := tally_step (hi e (by simp)).2.1 ha
    have t := ih (fun f hf => hi f (List.mem_cons_of_mem e hf))
      (a := step a e) (fun i => Nat.lt_of_lt_of_le (ha i) (run_above a [e] i))
    simp only [List.length_cons, run, List.foldl_cons] at t ⊢
    omega

def overflow (V : List Nat) (M : Nat) (es : History) : Nat :=
  (V.map (fun i => run (fun _ => 1) es i - M)).sum

private theorem cut_overflow {V : List Nat} {es : History} {v : Nat}
    (hd : V.Nodup) (hv : v ∈ V) (hn : ∀ x, ¬ block es x v) (k : Nat) :
    overflow (V.erase v) (k+1) (prune v es) ≤ overflow V (k+2) es := by
  have sub : (prune v es).Sublist es := (cut_structure _ _ _ _).1
  unfold overflow
  rw [((List.perm_cons_erase hv).map (fun i => run (fun _ => 1) es i - (k+2))).sum_nat]
  rw [List.map_cons, List.sum_cons]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply sum_le
  intro y hy
  have ne := (hd.mem_erase_iff.mp hy).1
  by_cases h : Received y es
  · have := prune_loss hn h ne
    omega
  · have h' : ¬ Received y (prune v es) := fun ⟨e,he,eq⟩ => h ⟨e,sub.subset he,eq⟩
    rw [run_unreceived _ h']
    omega

/-- Layer-count bound, with no hypothesis on intermediate sums. -/
theorem layer_bound {V : List Nat} {es : History} (hd : V.Nodup)
    (hi : inside V es) (hf : fresh es) {M : Nat} (hm : 0 < M) :
    es.length ≤ unitBound V.length M + overflow V M es := by
  cases M with
  | zero => contradiction
  | succ k =>
    induction k generalizing V es with
    | zero =>
      have h := tally_all (a := fun _ => 1) hi (fun _ => Nat.zero_lt_one)
      unfold overflow
      rw [Nat.zero_add]
      omega
    | succ k ih =>
      by_cases empty : V = []
      · subst V
        cases es with
        | nil => exact Nat.zero_le _
        | cons e es => exact False.elim (List.not_mem_nil (hi e (by simp)).1)
      obtain ⟨v,hv,hn⟩ := exists_pivot empty hi
      obtain ⟨hi',hf'⟩ := prune_structure v hi hf
      change es.length ≤ unitBound V.length (k+2) + overflow V (k+2) es
      have less := ih (hd.erase v) hi' hf' (by omega)
      have count := prune_count hv hi hf
      have layer := cut_overflow hd hv hn k
      have pos := List.length_pos_of_mem hv
      have recur := bound_step (V.length - 1) k
      rw [Nat.sub_add_cancel pos] at recur
      rw [List.length_erase_of_mem hv] at less
      omega

theorem unit_bound {V : List Nat} {es : History} (hd : V.Nodup)
    (hi : inside V es) (hf : fresh es) {M : Nat} (hm : 0 < M)
    (h : ∀ i ∈ V, run (fun _ => 1) es i ≤ M) :
    es.length ≤ unitBound V.length M := by
  have h0 : overflow V M es = 0 := by
    have he : V.map (fun i => run (fun _ => 1) es i - M) = V.map (fun _ => (0:Nat)) :=
      List.map_congr_left (fun i hi => Nat.sub_eq_zero_of_le (h i hi))
    unfold overflow
    rw [he]
    simp [List.map_const', List.sum_replicate_nat]
  simpa only [h0, Nat.add_zero] using layer_bound hd hi hf hm

/-- For equal positive initial entries there is no restriction on cycles. -/
theorem equal_bound {n K d : Nat} {es : History} (hd : 0 < d)
    (hl : Legal (List.range n) K (fun _ => d) es) :
    es.length ≤ greedy n K (fun _ => d) := by
  rw [greedy_const_div _ _ _ hd]
  have hs := safe_divide (K := K) hd (fun _ => 1) es (by simpa using hl.2.2)
  by_cases h : 0 < K / d
  · have b := unit_bound List.nodup_range hl.1 hl.2.1 h
      (fun i _ => safe_run hs i h)
    simpa using b
  · cases es with
    | nil => exact Nat.zero_le _
    | cons e es =>
      have bad : 1 + 1 ≤ K / d := hs.1
      omega

end RA
