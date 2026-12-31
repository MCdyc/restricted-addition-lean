import RestrictedAddition.LocalEquiv

namespace RA.Realize
open Grouped Pair

variable {L R B : List Nat} {es : History} {t δ : Nat}

/-- A local obstruction with the fewest distinguished rows, then the
fewest ordinary rows for its fixed distinguished list and capacity. -/
structure Critical (es : History) (L R : List Nat) (t δ : Nat) : Prop where
  setup : Setup es L R t
  small : R.length ≤ t+1
  pos : 0 < δ
  eq : (L.map (room es R t)).sum + unitBound R.length R.length + δ = (R.map (deg es)).sum
  mini : ∀ {W g T j}, Setup g T W j → W.length ≤ j+1 → W.length < R.length →
    (W.map (deg g)).sum ≤ (T.map (room g W j)).sum + unitBound W.length W.length
  miniL : ∀ {g T}, Setup g T R t → T.length < L.length → Local g T R t

theorem minimize (w : Setup es L R t) (sm : R.length ≤ t+1) (bad : ¬Local es L R t) :
    ∃ g T W j d, Critical g T W j d ∧ W.length ≤ R.length := by
  obtain ⟨a,⟨f,U,W,j,rfl,y,sz,wrong⟩,first⟩ := least_of_example
    (fun a => ∃ (f : History) (U W : List Nat) (j : Nat), W.length = a ∧
      Setup f U W j ∧ W.length ≤ j+1 ∧ ¬Local f U W j) ⟨_,_,_,_,_,rfl,w,sm,bad⟩
  obtain ⟨b,⟨g,T,rfl,z,fail⟩,second⟩ := least_of_example
    (fun b => ∃ (g : History) (T : List Nat), T.length = b ∧ Setup g T W j ∧ ¬Local g T W j)
    ⟨_,_,_,rfl,y,wrong⟩
  have le : W.length ≤ R.length :=
    Nat.le_of_not_lt fun l => first _ l ⟨_,_,_,_,rfl,w,sm,bad⟩
  let d := (W.map (deg g)).sum - ((T.map (room g W j)).sum + unitBound W.length W.length)
  unfold Local at fail
  refine ⟨g,T,W,j,d,⟨z,sz,by unfold d; omega,by unfold d; omega,?_,?_⟩,le⟩
  · intro X x P k u s l
    exact Classical.byContradiction (fun no => first _ l ⟨x,P,X,k,rfl,u,s,no⟩)
  · intro x P u l
    exact Classical.byContradiction (fun no => second _ l ⟨x,P,rfl,u,no⟩)

namespace Critical

theorem bad (c : Critical es L R t δ) : ¬Local es L R t := by
  have := c.pos
  have := c.eq
  unfold Local
  omega

theorem four (c : Critical es L R t δ) : 4 ≤ R.length :=
  four_or_more c.setup c.small c.bad

theorem incompatible (c : Critical es L R t δ) (p : B.Perm R) :
    ¬General.Compatible es L B := by
  intro a
  have br := p.length_eq
  have big := c.four
  have s := General.score (Gate.setup_perm c.setup p) (by omega) a
  have eq : room es B t = room es R t := by
    funext i
    unfold room sends
    rw [br,(p.filter _).length_eq]
  rw [eq,br,(p.map (deg es)).sum_nat] at s
  exact c.bad s

theorem global (c : Critical es L R t δ) :
    (R.length-1)*δ + totalFlex es L R t + indirect es R ≤ unitBound R.length R.length :=
  flex_bound c.setup c.small c.mini c.eq

theorem split (c : Critical es L R t δ) {A B : List Nat} (p : (A++B).Perm R)
    (left : 0 < A.length) (right : 0 < B.length) :
    δ + (B.map (unseen es A)).sum + (A.map (unseen es B)).sum +
      (L.map (overlap es A B t)).sum ≤ A.length * B.length :=
  split_bound c.setup c.small c.mini c.eq p left right

theorem few (c : Critical es L R t δ) (four : R.length = 4)
    (cl : Gate.Clear es R) : (induced es R).length ≤ 3 := by
  apply Nat.le_of_not_lt
  intro more
  apply c.bad
  have q := Quad.pay_four_or_more c.setup cl four more
  unfold Local
  rw [four,show unitBound 4 4 = 6 from rfl]
  exact q

theorem four_cases (c : Critical es L R t δ) (four : R.length = 4) :
    (δ = 1 ∧ totalFlex es L R t + indirect es R ≤ 3) ∨
    (δ = 2 ∧ totalFlex es L R t = 0 ∧ Gate.Clear es R ∧ (induced es R).length ≤ 3) := by
  have bound := c.global
  rw [four,show unitBound 4 4 = 6 from rfl] at bound
  have := c.pos
  by_cases d : δ = 1
  · left; omega
  have cl := Quad.clear_zero (es:=es) (R:=R) (by omega)
  exact .inr ⟨by omega,by omega,cl,c.few four cl⟩

end Critical

def NoCritical : Prop := ∀ g T B j d, ¬Critical g T B j d

theorem uniform_iff_minimum : UniformSet ↔ NoCritical := by
  rw [uniform_iff_local]
  constructor
  · exact fun ok _ _ _ _ _ c => c.bad (ok c.setup c.small)
  · intro rem g T B j w sm
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,_,_,_,c,_⟩ := minimize w sm bad
    exact rem _ _ _ _ _ c

end RA.Realize
