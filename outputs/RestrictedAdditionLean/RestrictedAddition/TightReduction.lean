import RestrictedAddition.RefinedFour

namespace RA
open Grouped Pair Realize Realize.CoreCut

variable {R L V : List Nat} {es : History} {t δ h : Nat}

/-- The distinguished rows can be made exactly exceptional, with the
additional ordinary vertices of low indegree removed from their paths. -/
structure TightLocal (es : History) (L R : List Nat) (t δ : Nat) : Prop
    extends Bare es L R t δ where
  actualRows : ∀ m, R++L ⊆ List.range m → (exceptions m es).Perm R
  strong : ∀ x ∈ R, ∀ y ∈ R, SameComponent (backbone es L R t) x y
  many : 2 ≤ (active es L R t).length
  root : Gate.Clear es R →
    ∃ x ∈ R, ∃ y ∈ R, ¬path x y es ∧ ¬path y x es ∧ General.MissedRoot es L x y
  gap : (L.map (fun i => min (pad es R t i) (L.idxOf i - ordinary es L i))).sum ≤
    penalty es L R t
  sameRow : es.length ≤ unitBound (R++L).length (t+1) →
    ∃ y ∈ L, 0 < pad es R t y ∧
      ∃ i ∈ L, L.idxOf i < L.idxOf y ∧ ¬adj es i y ∧ path y i es.reverse ∧
        (∀ j ∈ L, L.idxOf j < L.idxOf i → (j,y) ∈ es) ∧
        ∃ a ∈ R, (a,i) ∈ es ∧ (a,y) ∉ es

theorem tight_of_bare (s : Bare es L R t δ) : TightLocal es L R t δ := by
  have c := s.toCritical
  refine ⟨s,fun _ sub => c.actual sub,c.toCut.active_strong,?_,General.critical_missed c,
    s.toSaturated.gap_le_penalty,s.toSaturated.blocked⟩
  have act (i : Nat) (hi : i ∈ L) (large : t < ordinary es L i + R.length) :
      i ∈ active es L R t := by
    have iv := List.mem_append_right R hi
    have up := (width_spec s.setup.nd s.setup.hi iv).mpr (s.setup.cap i iv)
    have lo := (degree_width s.setup.nd s.setup.hi s.setup.hf iv).1
    have eq := degree_parts s.setup i
    exact List.mem_filter.mpr ⟨hi,decide_eq_true ⟨large,by omega⟩⟩
  obtain ⟨i,hi,j,hj,ne,a,b⟩ := c.two_high
  have nd : [i,j].Nodup := by simp [ne]
  exact nd.length_le_of_subset (by simp [act i hi a,act j hj b])

/-- For every failure, either we have a four-row witness or we have a
strictly smaller LOCAL witness whenever either of the two tests fails. -/
theorem descend (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L) :
    FourFailure ∨ ∃ a T B j d, TightLocal a T B j d ∧ Residual a T B j d ∧
      B.length ≤ R.length ∧ (¬LimitedCore es L R h → B.length < R.length) := by
  by_cases yes : FourFailure
  · exact .inl yes
  obtain ⟨_,_,_,w,sm,bad⟩ := project b p hc
  obtain ⟨_,_,B,j,_,c,le⟩ := minimize w sm bad
  obtain ⟨a,T,d,s,_,_⟩ := c.bare
  refine .inr ⟨a,T,B,j,d,tight_of_bare s,s.toCritical.residual yes,le,?_⟩
  intro fails
  apply Nat.lt_of_not_ge
  intro weak
  apply fails
  apply limited_core b p hc
  intro W g U k z small lt
  exact c.mini z small (by omega)

/-- The original short and peak witnesses can be retained at the same
time as the stronger local normalization. -/
def TightObstruction : Prop :=
  ∃ n W f k g j a L R t δ, Joint n W f k g j a L R t δ ∧ TightLocal a L R t δ

theorem compress_tight (b : Loss V es h) : FourFailure ∨ TightObstruction := by
  by_cases yes : FourFailure
  · exact .inl yes
  obtain ⟨n,W,f,k,g,j,_,_,R,t,_,u,_⟩ := (compress_to_four_or_joint b).resolve_left yes
  obtain ⟨a,L,d,s,_,_⟩ := u.localMin.bare
  exact .inr ⟨n,W,f,k,g,j,a,L,R,t,d,
    ⟨u.short,u.peak,u.rigid,u.elastic,u.lengths,s.toCritical,s.toCritical.limit u.short.smaller,
      u.left,u.right,u.actualShort,u.actualPeak,s.toCritical.residual yes⟩,tight_of_bare s⟩

theorem uniform_reduction_iff_tight :
    UniformReduction ↔ (TightObstruction → UniformFourFailure) := by
  rw [← reduction_iff_uniform_reduction,← four_iff_uniform_failure]
  constructor
  · rintro r ⟨_,_,_,_,_,_,_,_,_,_,_,u,_⟩
    exact r _ _ _ u.short.loss
  · intro step V g k b
    exact (compress_tight b).elim id step

theorem uniform_iff_tight : UniformSet ↔ ¬FourFailure ∧ ¬TightObstruction := by
  rw [uniform_iff_reduction,reduction_iff_uniform_reduction,uniform_reduction_iff_tight,
    ← four_iff_uniform_failure,← no_four_iff]
  exact ⟨fun ⟨r,z⟩ => ⟨z,fun w => z (r w)⟩,fun ⟨z,a⟩ => ⟨fun w => (a w).elim,z⟩⟩

theorem positive_of_tight (step : TightObstruction → UniformFourFailure)
    (quad : Quad.ZeroStatement) : PositiveGreedy :=
  positive_of_reduction (reduction_iff_uniform_reduction.mpr (uniform_reduction_iff_tight.mpr step)) quad

end RA
