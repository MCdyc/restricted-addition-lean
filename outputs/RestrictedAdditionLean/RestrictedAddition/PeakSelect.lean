import RestrictedAddition.MaxLoss
import RestrictedAddition.HiddenEdit

namespace RA
open Grouped

variable {V : List Nat} {es : History} {h : Nat}

def Loss (V : List Nat) (g : History) (h : Nat) :=
  V.Nodup ∧ inside V g ∧ fresh g ∧ 0 < h ∧
  unitBound V.length h + rowOverflow V g h < g.length


theorem smallest_loss (u : Loss V es h) :
    ∃ W : List Nat, ∃ f k, W.length ≤ V.length ∧ Loss W f k ∧ Smaller W := by
  obtain ⟨a,⟨W,f,k,rfl,b⟩,first⟩ := least_of_example
    (fun a => ∃ W : List Nat, ∃ f k, W.length = a ∧ Loss W f k) ⟨_,V,es,h,rfl,u⟩
  refine ⟨W,f,k,Nat.le_of_not_lt (fun l => first _ l ⟨_,_,_,rfl,u⟩),b,?_⟩
  intro X g j l nd hi hf pj
  exact Nat.le_of_not_lt fun bad => first _ l ⟨_,_,_,rfl,nd,hi,hf,pj,bad⟩

theorem peak_at (u : Loss V es h) (sm : Smaller V) :
    ∃ f k, Peak V f k := by
  let N := unitBound V.length V.length
  let score (f : History) (k : Nat) :=
    N - f.length + (unitBound V.length k + rowOverflow V f k)
  obtain ⟨a,⟨g,j,v,eg⟩,l₁⟩ := least_of_example
    (fun a => ∃ g j, Loss V g j ∧ score g j = a) ⟨_,es,h,u,rfl⟩
  obtain ⟨b,⟨f,t,w,ef,lf⟩,l₂⟩ := least_of_example
    (fun b => ∃ f t, Loss V f t ∧ score f t = a ∧ N - f.length = b)
    ⟨_,g,j,v,eg,rfl⟩
  obtain ⟨k,⟨z,ek⟩,l₃⟩ := least_of_example
    (fun k => Loss V f k ∧ score f k = a) ⟨_,w,ef⟩
  have low (y : History) (i : Nat) (m : Loss V y i) : a ≤ score y i :=
    Nat.le_of_not_lt fun lt => l₁ _ lt ⟨_,_,m,rfl⟩
  obtain ⟨nd,hi,hf,pos,bad⟩ := z
  have bf : f.length ≤ N := pair_bound nd hi hf
  refine ⟨f,k,nd,hi,hf,pos,bad,sm,?_,?_,?_⟩
  · intro y i yi yf ip
    have by' : y.length ≤ N := pair_bound nd yi yf
    by_cases q : unitBound V.length i + rowOverflow V y i < y.length
    · have l := low y i ⟨nd,yi,yf,ip,q⟩
      unfold score at l ek
      omega
    omega
  · intro y i yi yf ip longer
    have by' : y.length ≤ N := pair_bound nd yi yf
    by_cases q : unitBound V.length i + rowOverflow V y i < y.length
    · have m : Loss V y i := ⟨nd,yi,yf,ip,q⟩
      have l := low y i m
      have ne : score y i ≠ a := fun e => l₂ _ (by show N - y.length < b; omega) ⟨_,_,m,e,rfl⟩
      unfold score at ne l ek
      omega
    omega
  · intro i ip lt
    by_cases q : unitBound V.length i + rowOverflow V f i < f.length
    · have m : Loss V f i := ⟨nd,hi,hf,ip,q⟩
      have l := low f i m
      have ne : score f i ≠ a := fun e => l₃ _ lt ⟨m,e⟩
      unfold score at ne l ek
      omega
    omega

theorem peak_witness (b : Loss V es h) :
    ∃ W : List Nat, ∃ f j, W.length ≤ V.length ∧ Peak W f j := by
  obtain ⟨W,g,k,le,u,sm⟩ := smallest_loss b
  obtain ⟨f,j,p⟩ := peak_at u sm
  exact ⟨W,f,j,le,p⟩

theorem Peak.reverse_missing (p : Peak V es h) {x y : Nat} (hx : x ∈ V) (hy : y ∈ V)
    (ne : x ≠ y) (no : ¬adj es x y) : path y x es.reverse := by
  apply Classical.byContradiction
  intro nr
  obtain ⟨fs,perm,hi,hf,step⟩ := insert_of_no_reverse p.hi p.hf hx hy ne no nr
  have len : fs.length = es.length + 1 := perm.length_eq
  have lo := p.cost hi hf (by omega)
  have up := insert_overflow (h:=h) p.nd step
  omega

end RA
