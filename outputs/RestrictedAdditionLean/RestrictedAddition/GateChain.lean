import RestrictedAddition.FiveFinish

namespace RA.Gate
open Grouped Pair

/-- Any internal edge must be part of the directed chain B to C to A.
Either or both edges may be absent. A and B do not reach one another. -/
def ChainPattern (es : History) (R : List Nat) : Prop :=
  ∃ a b c, [a,b,c].Perm R ∧ hidden es c b ∧ ¬path a b es ∧ ¬path b a es ∧
    ¬path a c es ∧ (path b c es → (b,c) ∈ es) ∧ (path c a es → (c,a) ∈ es) ∧
    ∀ u ∈ R, ∀ v ∈ R, (u,v) ∈ es → (u=b ∧ v=c) ∨ (u=c ∧ v=a)

def Star (es : History) (R : List Nat) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, y ≠ z ∧
    (((x,y) ∈ es ∧ (x,z) ∈ es) ∨ ((y,x) ∈ es ∧ (z,x) ∈ es))

variable {es g tail : History} {R L D B : List Nat} {n m t : Nat}

theorem ChainPattern.no_star (nd : R.Nodup) (h : ChainPattern es R) : ¬Star es R := by
  obtain ⟨a,b,c,p,_,_,_,_,_,_,edges⟩ := h
  have dis := p.symm.nodup nd
  simp at dis
  rintro ⟨x,hx,y,hy,z,hz,ne,⟨xy,xz⟩ | ⟨yx,zx⟩⟩
  · have := edges x hx y hy xy
    have := edges x hx z hz xz
    grind
  · have := edges y hy x hx yx
    have := edges z hz x hx zx
    grind

theorem early_of_violation (w : Setup es L R t) (sm : 3 ≤ t) (three : R.length = 3)
    (bad : unitBound (3+L.length) (t+1) < es.length) :
    ∃ a b c ab bc ca, [a,b,c].Perm R ∧ Residue es L a b c t ab bc ca ∧
      (a,b) ∉ es ∧ ab.length < bc.length := by
  obtain ⟨a,b,c,ab,bc,ca,p,r⟩ := residue_of_violation w sm three bad
  have no := fun h => Nat.not_le_of_lt bad (Five.other_orders es L a b c t ab bc ca r h)
  exact ⟨a,b,c,ab,bc,ca,p,r,fun e => no (.inl e),Nat.lt_of_not_ge fun h => no (.inr h)⟩

theorem chain_of_violation (w : Setup es L R t) (sm : 3 ≤ t) (three : R.length = 3)
    (bad : unitBound (3+L.length) (t+1) < es.length) : ChainPattern es R := by
  obtain ⟨a,b,c,ab,bc,ca,p,r,miss,_⟩ := early_of_violation w sm three bad
  refine ⟨a,b,c,p,r.reverse,fun h => miss (r.onlyAB h),r.ba,r.ac,r.onlyBC,r.onlyCA,?_⟩
  intro u hu v hv e
  have h := p.symm.subset hu
  have j := p.symm.subset hv
  have d := (w.hi _ e).2.2
  have na := r.first.rev
  have nb := r.second.rev
  have nc := r.third.rev
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h j
  change u ≠ v at d
  grind

theorem chain_restrict (gi : inside B g) (ft : ∀ i ∈ B, ∀ j, (i,j) ∉ tail)
    (sub : R ⊆ B) (h : ChainPattern (g++tail) R) : ChainPattern g R := by
  obtain ⟨a,b,c,p,hid,x,y,z,bc,ca,edges⟩ := h
  have sl : g.Sublist (g++tail) := List.sublist_append_left _ _
  have hc : c ∈ B := sub (p.subset (by simp))
  have hb : b ∈ B := sub (p.subset (by simp))
  exact ⟨a,b,c,p,⟨restrict_path gi ft hc hid.1,fun e => hid.2 (sl.subset e)⟩,
    fun e => x (pathMono sl e),fun e => y (pathMono sl e),fun e => z (pathMono sl e),
    fun e => (List.mem_append.mp (bc (pathMono sl e))).resolve_right (ft b hb c),
    fun e => (List.mem_append.mp (ca (pathMono sl e))).resolve_right (ft c hc a),
    fun _ hi _ hj e => edges _ hi _ hj (sl.subset e)⟩

theorem critical_chain (hi : inside (List.range n) es) (hf : fresh es)
    (hr : RowBound n m es) (large : 3 < m)
    (b : CriticalBlock n m es D B)
    (bad : unitBound (D++B).length m < ((D++B).map (deg es)).sum)
    (p : (R++L).Perm B) (clean : CleanRows (induced es B) L) (three : R.length = 3) :
    ChainPattern (induced es B) R := by
  obtain ⟨fs,fi,ff,fr,pm,fc,⟨tail,eq,no⟩,cost⟩ := attach_block hi hf hr b p clean
  obtain ⟨T,w,_,_,sz⟩ := local_setup (by omega) fi ff fr b.nd pm fc
  have loss := Nat.lt_of_lt_of_le bad cost
  rw [degree_sum_on b.nd fi,sz,three] at loss
  have pat := chain_of_violation w (by omega) three (by rw [Nat.sub_add_cancel (by omega)]; exact loss)
  rw [eq] at pat
  have gi : inside B (induced es B) := by
    intro e he
    obtain ⟨mem,z⟩ := List.mem_filter.mp he
    obtain ⟨x,y⟩ := of_decide_eq_true z
    exact ⟨x,y,(hi _ mem).2.2⟩
  exact chain_restrict gi no (List.append_subset.mp p.subset).1 pat

end RA.Gate
