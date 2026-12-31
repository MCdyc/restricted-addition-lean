import RestrictedAddition.GeneralSpace

namespace RA.General
open Pair Grouped

structure Frame where
  es : History
  L : List Nat
  R : List Nat

namespace Frame
variable (f : Frame)

def allowed (i : Nat) : Space := fun x => ∀ v ∈ f.R, (v,i) ∈ f.es → x v = 0

def known (i : Nat) (T : Space) : Prop := ∀ v ∈ f.R, path i v f.es → T (unit f.R v)

theorem allowed_closed (i : Nat) : Closed f.R (f.allowed i) := by
  refine ⟨fun {_} z v hv _ => z v hv,?_,?_⟩
  · intro x y hx hy v hv e
    simp [plus,hx v hv e,hy v hv e,Rat.add_zero]
  · intro q x hx v hv e
    simp [sm,hx v hv e]

theorem allow_basis {i v : Nat} (no : (v,i) ∉ f.es) : f.allowed i (basis v) := by
  intro u _ hu
  have ne : u ≠ v := by rintro rfl; contradiction
  simp [basis,ne]

/-- A mark at i must fit its forbidden senders. At an ordinary edge
the predecessor covers that vector using its own marks and the
exceptional rows knowing its label. -/
structure Safe (S : Nat → Space) : Prop where
  bounded : ∀ i ∈ f.L, ∀ v, S i v → f.allowed i v
  edge : ∀ i ∈ f.L, ∀ j ∈ f.L, (i,j) ∈ f.es →
    ∀ T : Space, Closed f.R T → (∀ v, S i v → T v) → f.known i T → ∀ v, S j v → T v

def W (i : Nat) : Space :=
  hull f.R (fun v => ∃ S : Nat → Space, f.Safe S ∧ S i v)

def covers (i : Nat) (T : Space) := Closed f.R T ∧ ∀ v, f.W i v → T v

theorem safe : f.Safe f.W := by
  constructor
  · intro i hi v hv
    exact hv (f.allowed i) (f.allowed_closed i) (by
      rintro y ⟨S,s,b⟩
      exact s.bounded i hi y b)
  · intro i hi j hj e T cl inc kn v hv
    exact hv T cl (by
      rintro y ⟨S,s,b⟩
      exact s.edge i hi j hj e T cl (fun x hx => inc x (hull_mem ⟨S,s,hx⟩)) kn y b)

theorem wc (i : Nat) : Closed f.R (f.W i) := hull_closed _ _

/-- A region can acquire another vector if allowed there and
every exterior predecessor can pay for it. -/
theorem offer {Z : Pred} {v : Vec}
    (fit : ∀ i ∈ f.L, Z i → f.allowed i v)
    (edge : ∀ i ∈ f.L, Ext f.L f.es Z i →
      ∀ T : Space, f.covers i T → f.known i T → T v) :
    ∀ i, Z i → f.W i v := by
  let U (i : Nat) (y : Vec) := f.W i y ∨ (Z i ∧ y = v)
  have su : f.Safe U := by
    constructor
    · rintro i hi y (h|⟨z,rfl⟩)
      · exact f.safe.bounded i hi y h
      · exact fit i hi z
    · intro i hi j hj e T cl inc kn y hy
      have w : ∀ x, f.W i x → T x := fun x hx => inc x (.inl hx)
      rcases hy with h|⟨z,rfl⟩
      · exact f.safe.edge i hi j hj e T cl w kn y h
      · by_cases m : Z i
        · exact inc _ (.inr ⟨m,rfl⟩)
        · exact edge i hi ⟨m,j,hj,z,e⟩ T ⟨cl,w⟩ kn
  exact fun i z => hull_mem ⟨U,su,.inr ⟨z,rfl⟩⟩


theorem slots (nd : f.R.Nodup) (i : Nat) (hi : i ∈ f.L) (k : Nat)
    (h : Pivot (f.W i) k) : sends f.es f.R i ≤ k := by
  obtain ⟨x,hx,d⟩ := h
  unfold sends
  apply d.roots (nd.filter _)
  intro v hv
  obtain ⟨hr,e⟩ := List.mem_filter.mp hv
  exact f.safe.bounded i hi x hx v hr (of_decide_eq_true e)

end Frame
end RA.General

