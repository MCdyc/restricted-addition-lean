import RestrictedAddition.QuadDeletion
import RestrictedAddition.QuadDegree

namespace RA.Quad
open Pair Grouped Gate

variable {V L R X Y : List Nat} {es : History} {h : Nat}

theorem induced_nested (es : History) (sub : Y ⊆ X) :
    induced (induced es X) Y = induced es Y := by
  unfold induced
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases mem : e.1 ∈ Y ∧ e.2 ∈ Y
  · simp [mem.1,mem.2,sub mem.1,sub mem.2]
  · rw [decide_eq_false mem, Bool.false_and]

private theorem fixed (hi : inside V es) : induced es V = es :=
  List.filter_eq_self.mpr fun e he => decide_eq_true ⟨(hi e he).1,(hi e he).2.1⟩

def Minimum (P : Nat → Nat → Prop) (X : List Nat) (g : History) :=
  ∀ Y : List Nat, Y ⊆ X → Y.length < X.length → Y.Nodup → ∀ k : Nat, 0 < k →
    P Y.length k →
    (induced g Y).length ≤ unitBound Y.length k + rowOverflow Y (induced g Y) k

/-- A smallest failing induced history, keeping exactly the same four
distinguished vertices. P can restrict the pair (size, threshold). -/
theorem select (w : ClearFour V es R L) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length)
    (P : Nat → Nat → Prop) (base : P V.length h) :
    ∃ X T j, X ⊆ V ∧ R ⊆ X ∧ ClearFour X (induced es X) R T ∧ 0 < j ∧ P X.length j ∧
      unitBound X.length j + rowOverflow X (induced es X) j < (induced es X).length ∧
      Minimum P X (induced es X) := by
  let fail := fun m => ∃ (X : List Nat) (k : Nat), X.length = m ∧ X ⊆ V ∧ X.Nodup ∧
    0 < k ∧ P X.length k ∧
    unitBound X.length k + rowOverflow X (induced es X) k < (induced es X).length
  have ex : ∃ m, fail m := ⟨V.length,V,h,rfl,List.Subset.refl _,w.nd,pos,base,by
    rwa [fixed w.hi]⟩
  obtain ⟨_,⟨X,j,rfl,sub,nx,pj,ok,loss⟩,least⟩ := least_of_example fail ex
  obtain ⟨T,q⟩ := w.restrict sub nx
  have eq := List.Sublist.eq_of_length List.filter_sublist
    ((q.size pj loss).1.trans (w.size pos bad).1.symm)
  rw [eq] at q
  have insideR : R ⊆ X := fun _ hi => of_decide_eq_true (List.filter_eq_self.mp eq _ hi)
  refine ⟨X,T,j,sub,insideR,q,pj,ok,loss,?_⟩
  intro Y sy lt ny k pk a
  rw [induced_nested es sy]
  exact Nat.le_of_not_lt fun b => least Y.length lt ⟨Y,k,rfl,sy.trans sub,ny,pk,a,b⟩

theorem fixed_gap (w : ClearFour V es R L) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    ∃ X T j, X ⊆ V ∧ R ⊆ X ∧ ClearFour X (induced es X) R T ∧
      R.length = 4 ∧ 4 ≤ j ∧ j+3 ≤ X.length ∧ X.length-j = V.length-h ∧
      X.length ≤ 4*(V.length-h)+2 ∧ Hard (induced es X) X R ∧
      unitBound X.length j + rowOverflow X (induced es X) j < (induced es X).length := by
  obtain ⟨X,T,j,sub,keep,q,pj,eq,b,mini⟩ :=
    select w pos bad (fun n k => n-k = V.length-h) rfl
  obtain ⟨four,large,far⟩ := q.size pj b
  have bound := q.small pj b (by
    intro x hx
    apply mini _ List.erase_subset _ (q.nd.erase x) _ (by omega)
    · rw [List.length_erase_of_mem hx]
      omega
    · rw [List.length_erase_of_mem hx]
      omega)
  rw [eq] at bound
  exact ⟨X,T,j,sub,keep,q,four,large,far,eq,bound,
    hard_of_loss q.nd q.hi q.hf pj q.p q.hc q.cl four b,b⟩

end RA.Quad
