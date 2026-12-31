import RestrictedAddition.RobustLocal
import RestrictedAddition.LocalSaturation

namespace RA.Realize
open Grouped

variable {L R : List Nat} {es fs : History} {t δ x y : Nat}

structure Bare (es : History) (L R : List Nat) (t δ : Nat) : Prop
    extends Saturated es L R t δ where
  prefixFix : PrefixRigid (R++L) es
  rigid : ∀ f : History, inside (R++L) f → fresh f → f.length = es.length →
    CleanRows f L → ordinaryCharge f L R.length t ≤ ordinaryCharge es L R.length t →
    (∀ i j, path i j f → path i j es) →
      ∀ i ∈ R++L, ∀ j ∈ R++L, path i j es → path i j f

private theorem loss_sum {L : List Nat} (a b : Nat → Nat) (le : ∀ i ∈ L, a i ≤ b i) :
    (L.map a).sum ≤ (L.map b).sum ∧
    (∀ i ∈ L, a i < b i → (L.map a).sum < (L.map b).sum) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    obtain ⟨l,s⟩ := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
    have := le j List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro i hi lt
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · have := s i h lt
      omega

private theorem reach_compare (step : ∀ i j, path i j fs → path i j es) (V : List Nat) (j : Nat) :
    width V fs j ≤ width V es j ∧
    (∀ x ∈ V, path x j es → ¬path x j fs → width V fs j < width V es j) := by
  induction V with
  | nil => simp [width]
  | cons i V ih =>
    obtain ⟨low,drop⟩ := ih
    have go := step i j
    have g₁ := reaches_spec i j fs
    have g₂ := reaches_spec i j es
    unfold width at *
    simp only [List.filter_cons,List.mem_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> grind


private theorem edited (s : Saturated es L R t δ) (hi : inside (R++L) fs)
    (fr : fresh fs) (len : fs.length = es.length) (cl : CleanRows fs L)
    (fee : ordinaryCharge fs L R.length t ≤ ordinaryCharge es L R.length t)
    (sub : ∀ i j, path i j fs → path i j es) :
    ∃ T d, Saturated fs T R t d ∧ T.Perm L := by
  obtain ⟨T,w,p,_⟩ := local_setup (Nat.zero_lt_succ t) hi fr
    (fun i hi' => by
      obtain ⟨S,h,k⟩ := s.setup.cap i hi'
      exact ⟨S,fun j p => h _ (sub _ _ p),k⟩)
    s.setup.nd (.refl _) cl
  change Setup fs T R t at w
  have same : ordinary fs T = ordinary fs L := by
    funext i
    unfold ordinary
    simp only [p.mem_iff]
  have eq : ordinaryCharge fs T R.length t = ordinaryCharge fs L R.length t := by
    unfold ordinaryCharge
    rw [same,(p.map _).sum_nat]
  have := s.pos
  obtain ⟨d,c,_⟩ := s.toCritical.retain w p.length_eq (by omega)
  refine ⟨T,d,⟨c,?_⟩,p⟩
  intro g U a e b
  rw [len]
  exact s.maximal a (e.trans p.length_eq) b

/-- Work among saturated local counterexamples on fixed vertex sets. The
ordinary order can be chosen again after changing the history. -/
theorem Saturated.bare (s : Saturated es L R t δ) :
    ∃ f T d, Bare f T R t d ∧ T.Perm L ∧ f.length = es.length := by
  let V := R++L
  obtain ⟨k,⟨g,T,d,u,p,len,eq⟩,least⟩ := least_of_example
    (fun k => ∃ g T d, Saturated g T R t d ∧ T.Perm L ∧ g.length = es.length ∧
      (V.map (width V g)).sum = k) ⟨_,es,L,δ,s,.refl _,rfl,rfl⟩
  obtain ⟨f,perm,sub,c,rig⟩ := u.toCritical.normalize
  have sat : Saturated f T R t d := by
    refine ⟨c,?_⟩
    intro a B w e b
    rw [perm.length_eq]
    exact u.maximal w e b
  have fl := perm.length_eq.trans len
  refine ⟨f,T,d,⟨sat,rig,?_⟩,p,fl⟩
  intro a hi hf sz clean fee step x hx y hy hit
  apply Classical.byContradiction
  intro no
  obtain ⟨B,D,m,v⟩ := edited sat hi hf sz clean fee step
  have pv := (p.append_left R).subset
  have drop := (reach_compare step V y).2 x (pv hx) hit no
  have lt := (loss_sum (L:=V) (width V a) (width V f)
    (fun i _ => (reach_compare step V i).1)).2 y (pv hy) drop
  have le := (loss_sum (L:=V) (width V f) (width V g)
    (fun i _ => (reach_compare sub V i).1)).1
  exact least _ (Nat.lt_of_lt_of_le lt (by rw [← eq]; exact le)) ⟨a,B,D,m,v.trans p,sz.trans fl,rfl⟩

/-- If x receives y indirectly but x sent to y, then after the deletion
of that operation there is still an ascending or descending return.
This applies also to ordinary y. -/
theorem Bare.protected_pair (s : Bare es L R t δ) (hx : x ∈ R)
    (back : (x,y) ∈ es) (hidden : (y,x) ∉ es) (hit : path y x es) :
    path x y (es.erase (x,y)) ∨ path x y (es.erase (x,y)).reverse := by
  by_cases asc : path x y (es.erase (x,y))
  · exact .inl asc
  right
  apply Classical.byContradiction
  intro desc
  obtain ⟨f,p,len,hi,hf,step,res⟩ := flip_hidden s.setup.hi s.setup.hf back hidden hit desc
  have clean : CleanRows f L := by
    intro a b hb ne go
    have old := s.setup.hc a b hb ne (step a b go)
    have diff : (a,b) ≠ (x,y) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact asc (res go)
    exact p.symm.subset (List.mem_cons_of_mem _ ((List.mem_erase_of_ne diff).mpr old))
  have fee : ordinaryCharge f L R.length t ≤ ordinaryCharge es L R.length t := by
    unfold ordinaryCharge
    apply (loss_sum _ _ ?_).1
    intro i il
    have le : ordinary f L i ≤ ordinary es L i := by
      apply List.Nodup.length_le_of_subset ((senders_nodup hf i).filter _)
      intro a ha
      obtain ⟨h,m⟩ := List.mem_filter.mp ha
      refine List.mem_filter.mpr ⟨mem_senders.mpr ?_,m⟩
      rcases List.mem_cons.mp (p.subset (mem_senders.mp h)) with eq|e
      · exact ((List.nodup_append.mp s.setup.nd).2.2 x hx i il (Prod.mk.inj eq).2.symm).elim
      · exact List.mem_of_mem_erase e
    omega
  obtain ⟨vx,vy,_⟩ := s.setup.hi _ back
  exact asc (res (s.rigid f hi hf len clean fee step x vx y vy (pathOfEdge back)))

theorem Critical.bare (c : Critical es L R t δ) :
    ∃ f T d, Bare f T R t d ∧ T.length = L.length ∧ es.length ≤ f.length := by
  obtain ⟨g,U,b,u,eq,more⟩ := c.saturate
  obtain ⟨f,T,d,s,p,len⟩ := u.bare
  exact ⟨f,T,d,s,p.length_eq.trans eq,by omega⟩

end RA.Realize
