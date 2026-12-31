import RestrictedAddition.ActualProjection

namespace RA
open Grouped Pair Realize

/-- The only shapes still required in the original (not local) model. -/
def ActualResidual (n : Nat) (V : List Nat) (g : History) (h : Nat) : Prop :=
  let R := exceptions n g
  5 ≤ R.length ∨ (R.length = 4 ∧
    g.length = unitBound V.length h + rowOverflow V g h + 1 ∧
    0 < indirect g R ∧ indirect g R ≤ 3 ∧
    ∀ x ∈ R, ((R.erase x).map (unseen g [x])).sum + unseen g (R.erase x) x ≤ 2)

variable {V W L R : List Nat} {es g : History} {n h k t δ : Nat}

theorem four_or_more_actual (b : Loss V es h) (sub : V ⊆ List.range n) :
    4 ≤ (exceptions n es).length := by
  obtain ⟨T,p,hc⟩ := split_exceptions b.1 sub b.2.1
  obtain ⟨_,_,_,w,sm,fail⟩ := project b p hc
  exact four_or_more w sm fail

theorem compress_actual (b : Loss V es h) (sub : V ⊆ List.range n) :
    FourFailure ∨ ActualResidual n V es h := by
  have big := four_or_more_actual b sub
  by_cases f : (exceptions n es).length = 4
  · by_cases z : indirect es (exceptions n es) = 0
    · exact .inl (four_failure_of_exact b sub f z)
    obtain ⟨T,p,hc⟩ := split_exceptions b.1 sub b.2.1
    exact .inr (.inr ⟨f,actual_four b p hc f (by omega)⟩)
  · exact .inr (.inl (by omega))

theorem compress_two_excess (b : Loss V es h) (sub : V ⊆ List.range n)
    (few : (exceptions n es).length ≤ 4)
    (big : unitBound V.length h + rowOverflow V es h + 2 ≤ es.length) :
    FourFailure := by
  rcases compress_actual b sub with found | more | ⟨_,eq,_⟩
  · exact found
  · omega
  · omega

/-- Control of the size of the minimum vertex witness by ANY critical
local model, even when the two histories are unrelated. -/
theorem Realize.Critical.limit (c : Critical es L R t δ) (small : Smaller W) :
    W.length ≤ t+1+L.length := by
  obtain ⟨D,f,size,⟨nd,hi,hf,pos,bad⟩,_⟩ := concrete c.setup c.small c.bad
  apply Nat.le_of_not_lt
  intro lt
  apply Nat.not_le_of_lt bad
  exact small _ _ _ (by simp only [List.length_append]; omega) nd hi hf pos

/-- Different optimizations need not give the same history. The first
two witnesses share their vertex set, the third minimizes local row counts. -/
structure Joint (n : Nat) (W : List Nat) (f : History) (k : Nat)
    (g : History) (j : Nat) (a : History) (L R : List Nat) (t δ : Nat) : Prop where
  short : Short n W f k
  peak : ThinPeak W g j
  rigid : PrefixRigid W g
  elastic : Elastic W g j
  lengths : f.length ≤ g.length
  localMin : Critical a L R t δ
  limit : W.length ≤ t+1+L.length
  left : R.length ≤ (exceptions n f).length
  right : R.length ≤ (exceptions n g).length
  actualShort : ActualResidual n W f k
  actualPeak : ActualResidual n W g j
  localCases : Residual a L R t δ

def ObstructionToFour : Prop := ∃ n W f k g j a L R t δ, Joint n W f k g j a L R t δ

theorem compress_to_four_or_joint (b : Loss V es h) :
    FourFailure ∨ ∃ n W f k g j a L R t δ, Joint n W f k g j a L R t δ ∧
      W.length ≤ V.length ∧ R.length ≤ (exceptions (V.sum+1) es).length := by
  by_cases no : FourFailure
  · exact .inl no
  right
  obtain ⟨m,X,f,l,le,s⟩ := short_witness_le b
  obtain ⟨y,i,p⟩ := peak_at s.loss s.smaller
  obtain ⟨z,j,w⟩ := least_reach p
  obtain ⟨u,_,q,_,rig⟩ := w.sync_rigid
  have loss : Loss X u j := ⟨q.nd,q.hi,q.hf,q.pos,q.bad⟩
  have len := Nat.le_of_not_lt fun lt => Nat.not_le_of_lt q.bad (s.shorter u j lt q.hi q.hf q.pos)
  obtain ⟨T,perm,hc⟩ := split_exceptions s.nd s.sub s.hi
  obtain ⟨_,_,_,setup,sm,bad⟩ := project s.loss perm hc
  obtain ⟨a,B,C,t,d,c,_⟩ := minimize setup sm bad
  exact ⟨m,X,f,l,u,j,a,B,C,t,d,⟨s,q,rig,elasticStrong q.nd q.hi q.hf q.pos q.bad q.minimal,
    len,c,c.limit s.smaller,c.le_actual s.loss s.sub,c.le_actual loss s.sub,
    (compress_actual s.loss s.sub).resolve_left no,
    (compress_actual loss s.sub).resolve_left no,c.residual no⟩,le,c.le_actual b (Quad.labels V)⟩

theorem reduction_iff_joint : ReduceToFour ↔ (ObstructionToFour → FourFailure) := by
  constructor
  · rintro r ⟨_,_,_,_,_,_,_,_,_,_,_,w⟩
    exact r _ _ _ w.short.loss
  · intro step X f l b
    rcases compress_to_four_or_joint b with result | ⟨m,Y,a,i,u,j,v,B,C,s,d,w,_⟩
    · exact result
    exact step ⟨m,Y,a,i,u,j,v,B,C,s,d,w⟩

theorem uniform_iff_joint : UniformSet ↔ ¬FourFailure ∧ ¬ObstructionToFour := by
  rw [uniform_iff_reduction,reduction_iff_joint,← no_four_iff]
  exact ⟨fun ⟨r,z⟩ => ⟨z,fun w => z (r w)⟩,fun ⟨z,a⟩ => ⟨fun w => (a w).elim,z⟩⟩

theorem positive_of_joint (step : ObstructionToFour → FourFailure)
    (quad : Quad.ZeroStatement) : PositiveGreedy :=
  positive_of_reduction (reduction_iff_joint.mpr step) quad

end RA
