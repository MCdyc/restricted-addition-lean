import RestrictedAddition.Threshold
import RestrictedAddition.Pivot

namespace RA.MissingHunt

variable {a b : History} {h : Nat} {B : List Nat}

theorem width_mono (inc : a.Sublist b) (B : List Nat) (i : Nat) :
    width B a i ≤ width B b i := by
  induction B with
  | nil => simp [width]
  | cons x xs ih =>
    unfold width at *
    simp only [List.filter_cons]
    have hm : reaches x i a = true → reaches x i b = true := fun he =>
      (reaches_spec _ _ _).mpr (pathMono inc ((reaches_spec _ _ _).mp he))
    split <;> split <;> (try simp only [List.length_cons]) <;>
      first | omega | (rename_i h1 h2; exact False.elim (h2 (hm h1)))

private theorem sum_mono (T : List Nat) (u v : Nat → Nat) (le : ∀ i, u i ≤ v i) :
    (T.map u).sum ≤ (T.map v).sum := by
  induction T with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le x) ih

theorem overflow_mono (inc : a.Sublist b) (B : List Nat) (h : Nat) :
    rowOverflow B a h ≤ rowOverflow B b h :=
  sum_mono B _ _ (fun i => Nat.sub_le_sub_right (width_mono inc B i) h)

/-- If a one-edge extension violates the inequality and the predecessor
does not, that predecessor must be tight at the same threshold. In
particular both one-edge subhistories of a two-edge insertion must be
tight after the single-insertion tests have excluded violations. -/
theorem predecessor_tight (inc : a.Sublist b) (len : b.length = a.length + 1)
    (ok : a.length ≤ unitBound B.length h + rowOverflow B a h)
    (bad : unitBound B.length h + rowOverflow B b h < b.length) :
    a.length = unitBound B.length h + rowOverflow B a h ∧
    rowOverflow B b h = rowOverflow B a h ∧
    b.length = unitBound B.length h + rowOverflow B b h + 1 := by
  have := overflow_mono inc B h
  omega

/-- Each individual row above the threshold keeps exactly its labels
when any one operation is deleted from a minimal violation. -/
theorem predecessor_labels (inc : a.Sublist b) (len : b.length = a.length + 1)
    (ok : a.length ≤ unitBound B.length h + rowOverflow B a h)
    (bad : unitBound B.length h + rowOverflow B b h < b.length)
    {i : Nat} (hi : i ∈ B) (big : h < width B b i)
    {x : Nat} (hx : x ∈ B) (hey : path x i b) :
    path x i a := by
  have eq := (predecessor_tight inc len ok bad).2.1
  have strict (T : List Nat) (u v : Nat → Nat) (le : ∀ j, u j ≤ v j)
      (ht : i ∈ T) (lt : u i < v i) : (T.map u).sum < (T.map v).sum := by
    induction T with
    | nil => contradiction
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ht with rfl | hm
      · exact Nat.add_lt_add_of_lt_of_le lt (sum_mono ys _ _ le)
      · exact Nat.add_lt_add_of_le_of_lt (le y) (ih hm)
  apply Classical.byContradiction
  intro no
  have lt : width B a i < width B b i := by
    clear hi eq big ok bad
    induction B with
    | nil => contradiction
    | cons y ys ih =>
      have wh := width_mono inc ys i
      unfold width at *
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hx with rfl | mem
      · simp only [reaches_spec, no,hey,ite_true,ite_false,List.length_cons]
        omega
      · have lt := ih mem
        have hm : reaches y i a = true → reaches y i b = true := fun he =>
          (reaches_spec _ _ _).mpr (pathMono inc ((reaches_spec _ _ _).mp he))
        split <;> split <;> (try simp only [List.length_cons]) <;>
          first | omega | (rename_i h1 h2; exact False.elim (h2 (hm h1)))
  exact Nat.ne_of_lt (strict B (fun j => width B a j - h) (fun j => width B b j - h)
    (fun j => Nat.sub_le_sub_right (width_mono inc B j) h) hi
    (show width B a i - h < width B b i - h by omega)) eq.symm


end RA.MissingHunt

