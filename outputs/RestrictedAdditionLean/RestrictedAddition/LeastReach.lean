import RestrictedAddition.PeakSelect
import RestrictedAddition.HiddenUnlock
import RestrictedAddition.HiddenFlip

namespace RA

variable {V : List Nat} {es fs : History} {h : Nat}

structure ThinPeak (V : List Nat) (es : History) (h : Nat) : Prop extends Peak V es h where
  rigid : ∀ f : History, inside V f → fresh f → f.length = es.length →
    (∀ i j, path i j f → path i j es) → ∀ x ∈ V, ∀ y ∈ V, path x y es → path x y f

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

theorem Peak.shrink (p : Peak V es h)
    (hi : inside V fs) (hf : fresh fs) (len : fs.length = es.length)
    (step : ∀ i j, path i j fs → path i j es) : ∃ j, Peak V fs j := by
  have le : rowOverflow V fs h ≤ rowOverflow V es h :=
    (loss_sum _ _ (fun i _ => Nat.sub_le_sub_right (reach_compare step V i).1 h)).1
  let v := unitBound V.length h + rowOverflow V es h
  obtain ⟨j,⟨pos,eq⟩,early⟩ := least_of_example
    (fun k => 0 < k ∧ unitBound V.length k + rowOverflow V fs k ≤ v) ⟨h,p.pos,by unfold v; omega⟩
  unfold v at eq
  have bad := p.bad
  refine ⟨j,p.nd,hi,hf,pos,by omega,p.minimal,?_,?_,?_⟩
  · intro f k a b c
    have := p.best f k a b c
    omega
  · intro f k a b c lt
    have := p.strict f k a b c (by omega)
    omega
  · intro k pk lt
    apply Nat.lt_of_not_le
    intro le'
    apply early k lt
    refine ⟨pk,?_⟩
    unfold v
    omega

theorem least_reach (p : Peak V es h) : ∃ g k, ThinPeak V g k := by
  obtain ⟨a,⟨g,k,m,rfl⟩,least⟩ := least_of_example
    (fun a => ∃ g k, Peak V g k ∧ (V.map (width V g)).sum = a) ⟨_,es,h,p,rfl⟩
  refine ⟨g,k,m,?_⟩
  intro f fi ff eq step i vi j vj yes
  apply Classical.byContradiction
  intro no
  obtain ⟨l,b⟩ := m.shrink fi ff eq step
  have drop := (reach_compare step V j).2 i vi yes no
  have lt := (loss_sum (L:=V) (width V f) (width V g)
    (fun t _ => (reach_compare step V t).1)).2 j vj drop
  exact least _ lt ⟨f,l,b,rfl⟩

theorem ThinPeak.lock {x y : Nat} (p : ThinPeak V es h) (hx : x ∈ V) (hy : y ∈ V)
    (ne : x ≠ y) (na : (x,y) ∉ es) (hp : path x y es) : pinned x y es := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,perm,fi,ff,step,abs⟩ := unpin_hidden p.hi p.hf ne na no
  exact abs (p.rigid f fi ff perm.length_eq step x hx y hy hp)

end RA
