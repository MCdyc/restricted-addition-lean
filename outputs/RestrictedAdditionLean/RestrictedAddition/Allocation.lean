import RestrictedAddition.UniformPlan
namespace RA.Grouped

abbrev Marks := Nat → List Nat

def takeCount (L : List Nat) (M : Marks) (v : Nat) : Nat :=
  (L.filter fun i => decide (v ∈ M i)).length

structure Allocation (es : History) (L R : List Nat) (t : Nat) (M : Marks) : Prop where
  nd : ∀ i ∈ L, (M i).Nodup
  sub : ∀ i ∈ L, M i ⊆ R
  avoid : ∀ i ∈ L, ∀ v ∈ M i, (v,i) ∉ es
  size : ∀ i ∈ L, (M i).length = room es R t i

def hidden (es : History) (x v : Nat) : Prop := path x v es ∧ (x,v) ∉ es

end RA.Grouped
