import RestrictedAddition.QuadFlag

namespace RA.Quad
open Pair Grouped Tri

/-- A fixed assignment of the four coordinates to exceptional rows. -/
structure Frame where
  es : History
  L : List Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

namespace Frame
variable (f : Frame)

def allowed (i : Nat) : Space :=
  flag ((f.a,i) ∉ f.es) ((f.b,i) ∉ f.es) ((f.c,i) ∉ f.es) ((f.d,i) ∉ f.es)

def known (i : Nat) (T : Space) : Prop :=
  (path i f.a f.es → T ea) ∧ (path i f.b f.es → T eb) ∧
  (path i f.c f.es → T ec) ∧ (path i f.d f.es → T ed)

/-- A mark at i must fit its forbidden senders. At an ordinary edge
the predecessor covers that vector using its own marks and the
exceptional rows knowing its label. -/
structure Safe (S : Nat → Space) : Prop where
  bounded : ∀ i ∈ f.L, ∀ v, S i v → f.allowed i v
  edge : ∀ i ∈ f.L, ∀ j ∈ f.L, (i,j) ∈ f.es →
    ∀ T : Space, Closed T → (∀ v, S i v → T v) → f.known i T → ∀ v, S j v → T v

def W (i : Nat) : Space :=
  hull (fun v => ∃ S : Nat → Space, f.Safe S ∧ S i v)

def covers (i : Nat) (T : Space) := Closed T ∧ ∀ v, f.W i v → T v

theorem safe : f.Safe f.W := by
  constructor
  · intro i hi v hv
    exact hv (f.allowed i) (hull_closed _) (by
      rintro y ⟨S,s,b⟩
      exact s.bounded i hi y b)
  · intro i hi j hj e T cl inc kn v hv
    exact hv T cl (by
      rintro y ⟨S,s,b⟩
      exact s.edge i hi j hj e T cl (fun x hx => inc x (hull_mem ⟨S,s,hx⟩)) kn y b)

theorem wc (i : Nat) : Closed (f.W i) := hull_closed _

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

theorem slots (i : Nat) (hi : i ∈ f.L) :
    (pa (f.W i) → sends f.es [f.a,f.b,f.c,f.d] i ≤ 0) ∧
    (pb (f.W i) → sends f.es [f.a,f.b,f.c,f.d] i ≤ 1) ∧
    (pc (f.W i) → sends f.es [f.a,f.b,f.c,f.d] i ≤ 2) ∧
    (pd (f.W i) → sends f.es [f.a,f.b,f.c,f.d] i ≤ 3) := by
  obtain ⟨a,b,c,d⟩ := flag_bound (f.safe.bounded i hi)
  have sum : (sends f.es [f.a,f.b,f.c,f.d] i : Int) +
      (bit ((f.a,i) ∉ f.es) + bit ((f.b,i) ∉ f.es) + bit ((f.c,i) ∉ f.es) +
       bit ((f.d,i) ∉ f.es)) = 4 := by
    by_cases ha : (f.a,i) ∈ f.es <;> by_cases hb : (f.b,i) ∈ f.es <;>
      by_cases hc : (f.c,i) ∈ f.es <;> by_cases hd : (f.d,i) ∈ f.es <;>
      simp [bit,sends,ha,hb,hc,hd] <;> omega
  exact ⟨fun h => by have := a h; omega, fun h => by have := b h; omega,
    fun h => by have := c h; omega, fun h => by have := d h; omega⟩

end Frame
end RA.Quad
