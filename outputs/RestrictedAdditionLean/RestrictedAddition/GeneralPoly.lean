import RestrictedAddition.QuadPay

namespace RA.General
open Pair Grouped Gate

def Strong (es : History) (L : List Nat) (u v : Nat) := ∃ l, Gate.Link es L u v l ∧ Gate.Miss es L u v l

abbrev Vec := Nat → Rat
abbrev Space := Vec → Prop
def plus (x y : Vec) : Vec := fun i => x i + y i
def sm (q : Rat) (x : Vec) : Vec := fun i=> q*x i

def Degree : Nat → Vec → Prop
  | 0, x => ∃ c : Rat, c ≠ 0 ∧ ∀ i, x i = c
  | n+1, x => ∀ a : Nat, ∃ y : Vec, Degree n y ∧
      ∀ i, x i = x a + ((i : Rat) - a) * y i
variable {n k : Nat} {x y : Vec}
theorem Degree.scale (h : Degree n x) {q : Rat} (ne : q ≠ 0) :
    Degree n (sm q x) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨c,nc,e⟩ := h
    exact ⟨q*c,by simp [Rat.mul_eq_zero,ne,nc],fun i => by simp [sm,e]⟩
  | succ n ih =>
    intro a
    obtain ⟨u,d,e⟩ := h a
    refine ⟨_,ih d,?_⟩
    intro i
    simp only [sm]
    rw [e i]
    grind

theorem Degree.lower (h : Degree n x) (l : Degree k y) (lt : k < n) (q : Rat) :
    Degree n (plus x (sm q y)) := by
  induction n generalizing x y k with
  | zero => omega
  | succ n ih =>
    intro a
    obtain ⟨u,d,e⟩ := h a
    cases k with
    | zero =>
      obtain ⟨c,_,f⟩ := l
      refine ⟨u,d,?_⟩
      intro i
      simp only [plus,sm,f]
      rw [e i]
      grind
    | succ k =>
      obtain ⟨v,dv,ev⟩ := l a
      refine ⟨_,ih d dv (by omega),?_⟩
      intro i
      simp only [plus,sm]
      rw [e i,ev i]
      grind

def delta (a : Nat) (x : Vec) : Vec := fun i => ((i : Rat) - a) * x i
theorem Degree.next (h : Degree n x) (a : Nat) : Degree (n+1) (delta a x) := by
  intro b
  cases n with
  | zero =>
    obtain ⟨c,nc,e⟩ := h
    refine ⟨x,⟨c,nc,e⟩,?_⟩
    intro i
    simp only [delta,e]
    grind
  | succ n =>
    obtain ⟨u,d,e⟩ := h b
    refine ⟨_,h.lower d (by omega) ((b : Rat) - a),?_⟩
    intro i
    simp only [delta,plus,sm]
    rw [e i]
    grind

theorem Degree.roots (h : Degree n x) {B : List Nat} (nd : B.Nodup)
    (z : ∀ i ∈ B, x i = 0) : B.length ≤ n := by
  induction n generalizing x B with
  | zero =>
    obtain ⟨c,nc,e⟩ := h
    cases B with
    | nil => simp
    | cons a B => exact (nc ((e a).symm.trans (z a (by simp)))).elim
  | succ n ih =>
    cases B with
    | nil => simp
    | cons a B =>
      obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨u,d,e⟩ := h a
      apply Nat.succ_le_succ (ih d nd ?_)
      intro i hi
      have neq : (i : Rat) ≠ a := by simp [Rat.natCast_inj]; grind
      have ne : (i : Rat) - a ≠ 0 := by grind
      have he := e i
      rw [z i (by simp [hi]),z a (by simp),Rat.zero_add] at he
      exact (Rat.mul_eq_zero.mp he.symm).resolve_left ne

def newton : List Nat → Vec
  | [] => fun _ => 1
  | a::B => delta a (newton B)

theorem newton_degree (B : List Nat) : Degree B.length (newton B) := by
  induction B with
  | nil => exact ⟨1,by decide,fun _ => rfl⟩
  | cons a B ih => exact ih.next a

theorem newton_zero (B : List Nat) (i : Nat) : newton B i = 0 ↔ i ∈ B := by
  induction B with
  | nil => simp [newton]
  | cons a B ih =>
    have h : (i : Rat) - a = 0 ↔ (i : Rat) = a := by grind
    simp [newton,delta,Rat.mul_eq_zero,h,Rat.natCast_inj,ih]

variable {R : List Nat} {u v : Nat}
theorem idx_eq (hu : u ∈ R) (hv : v ∈ R) (eq : R.idxOf u = R.idxOf v) : u = v := by
  have e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
  have f := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
  grind

theorem mem_first (R : List Nat) (i : Nat) (le : n ≤ R.length) :
    i ∈ R.take n ↔ R.idxOf i < n := by
  induction R generalizing n with
  | nil => simp at le; simp [le]
  | cons a B ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases eq : a = i
      · simp [eq]
      · simp [List.idxOf_cons,eq,Ne.symm eq,ih (Nat.le_of_succ_le_succ le)]

def unit (R : List Nat) (v : Nat) : Vec :=
  let y := newton (R.take (R.idxOf v))
  sm (y v)⁻¹ y

def Shape (R : List Nat) (v : Nat) (x : Vec) : Prop :=
  x v = 1 ∧ ∀ u ∈ R, R.idxOf u < R.idxOf v → x u = 0

theorem unit_ok (hv : v ∈ R) : Degree (R.idxOf v) (unit R v) ∧ Shape R v (unit R v) := by
  have le := Nat.le_of_lt (List.idxOf_lt_length_iff.mpr hv)
  let y := newton (R.take (R.idxOf v))
  have e (i : Nat) : y i = 0 ↔ R.idxOf i < R.idxOf v :=
    (newton_zero _ _).trans (mem_first R i le)
  have nz : y v ≠ 0 := fun h => Nat.lt_irrefl _ ((e v).mp h)
  have one := Rat.inv_mul_cancel _ nz
  have nn : (y v)⁻¹ ≠ 0 := by intro bad; rw [bad] at one; simp at one
  have d : Degree (R.idxOf v) y := by
    have h := newton_degree (R.take (R.idxOf v))
    rw [List.length_take_of_le le] at h
    exact h
  refine ⟨d.scale nn,one,?_⟩
  intro u _ lt
  change (y v)⁻¹ * y u = 0
  rw [(e u).mpr lt]
  simp

def basis (v : Nat) : Vec := fun i => if i = v then 1 else 0

theorem basis_shape (R : List Nat) (v : Nat) : Shape R v (basis v) := by
  simp only [Shape,basis]
  grind

end RA.General

