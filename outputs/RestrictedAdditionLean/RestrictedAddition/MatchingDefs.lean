import RestrictedAddition.UniformClique

namespace RA

def ends : History → List Nat
  | [] => []
  | (a,b)::M => a::b::ends M

theorem ends_length (M : History) : (ends M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    obtain ⟨a,b⟩ := e
    simp only [ends,List.length_cons,ih]
    omega

def choices : History → List (List Nat)
  | [] => [[]]
  | (a,b)::M => (choices M).map (a :: ·) ++ (choices M).map (b :: ·)

/-- Every pair except possibly those listed in M is present. -/
def ExceptPairs (V : List Nat) (es M : History) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (x,y) ∉ M → (y,x) ∉ M → adj es x y

end RA
