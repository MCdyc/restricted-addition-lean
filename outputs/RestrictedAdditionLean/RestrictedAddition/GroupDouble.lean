import RestrictedAddition.GroupDefs

namespace RA.Grouped
open RA.Pair

private theorem sum_marks {L C D : List Nat} {g : Nat → Nat}
    (cn : C.Nodup) (cs : C ⊆ L) (dn : D.Nodup) (ds : D ⊆ L)
    (bound : ∀ i ∈ L, (if i ∈ C then 1 else 0) + (if i ∈ D then 1 else 0) ≤ g i) :
    C.length + D.length ≤ (L.map g).sum := by
  have le {T : List Nat} (nd : T.Nodup) (sub : T ⊆ L) :
      T.length ≤ (L.filter fun i => decide (i ∈ T)).length :=
    nd.length_le_of_subset (fun _ hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)
  refine Nat.le_trans (Nat.add_le_add (le cn cs) (le dn ds)) ?_
  clear le cs ds
  induction L with
  | nil => simp
  | cons i L ih =>
    have top := bound i List.mem_cons_self
    have rem := ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))
    by_cases x : i ∈ C <;> by_cases y : i ∈ D <;>
      simp [x,y] at top ⊢ <;> omega

private theorem oriented_double {es : History} {L : List Nat} {a b t h : Nat}
    (base : Base es L a b) (ready : Ready es L a b) (d : Nat → Nat) (da : d a ≤ h) (db : d b ≤ h)
    (cap : ∀ i ∈ a::b::L, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length + d i ≤ t+1)
    (g : Nat → Nat)
    (hg : ∀ i ∈ L, Area es L a (fun _ => True) i ∨ Area es L b (fun _ => True) i →
      min (2 - (edge es a i + edge es b i))
        (t - (ordinary es L i + h + edge es a i + edge es b i)) ≤ g i) :
    deg es a + deg es b + d a + d b ≤ h + h + 1 + (L.map g).sum := by
  obtain ⟨P,Q,U,E,D,k,c,hk,zero,one,pa,ub⟩ := ready
  obtain ⟨ha,hb,eq⟩ := pair_budget_offset base c.rev hk (fun e => (one e).1) d cap
  have balance := pair_offset (t := t-h) c k (by omega) (by omega) da db
  obtain ⟨C,cn,cs,cl,cy⟩ := mark base (Y P U) (t-h-1)
  obtain ⟨F,fn,fs,fl,fz⟩ := mark base (Z P Q U) (t-h-k)
  have miss : NoSend L es a (Z P Q U) := by
    rintro i hi (hq | ⟨hp,_⟩)
    · exact c.avoidQ i hi hq
    · exact c.avoidP i hi hp
  have second : k = 0 → NoSend L es b (Z P Q U) := by
    rintro z i hi (hq | ⟨_,hu⟩)
    · exact zero z i hi hq
    · exact c.avoidU i hi hu
  suffices C.length + F.length ≤ (L.map g).sum by
    unfold deg
    omega
  apply sum_marks cn cs fn fs
  intro i hi
  have ea : edge es a i ≤ 1 := by unfold edge; split <;> omega
  have eb : edge es b i ≤ 1 := by unfold edge; split <;> omega
  by_cases hc : i ∈ C
  · obtain ⟨hy,ny⟩ := cy i hc
    change ordinary es L i < t-h-1 at ny
    have credit := hg i hi (Or.imp (fun hp => pa i (.inl hp)) (ub i) hy)
    by_cases hf : i ∈ F
    · obtain ⟨hz,_⟩ := fz i hf
      have mb : (b,i) ∉ es := by
        by_cases z : k = 0
        · exact second z i hi hz
        · exact c.avoidU i hi (Or.resolve_left hy ((one (by omega)).2 i))
      have na : edge es a i = 0 := by simp [edge,miss i hi hz]
      have nb : edge es b i = 0 := by simp [edge,mb]
      rw [ite_eq_left hc,ite_eq_left hf]
      omega
    · rw [ite_eq_left hc,ite_eq_right hf]
      rcases hy with hp | hu
      · have na : edge es a i = 0 := by simp [edge,c.avoidP i hi hp]
        omega
      · have nb : edge es b i = 0 := by simp [edge,c.avoidU i hi hu]
        omega
  · rw [ite_eq_right hc]
    by_cases hf : i ∈ F
    · rw [ite_eq_left hf]
      obtain ⟨hz,nz⟩ := fz i hf
      change ordinary es L i < t-h-k at nz
      have credit := hg i hi (.inl (pa i (Or.elim hz Or.inr (fun hp => .inl hp.1))))
      have na : edge es a i = 0 := by simp [edge,miss i hi hz]
      by_cases z : k = 0
      · have nb : edge es b i = 0 := by simp [edge,second z i hi hz]
        omega
      · omega
    · simp [hf]

/-- The two exceptional rows of a group are paid for by its outside
    allowance, their one possible mutual edge, and marks in their zone. -/
theorem double {es : History} {L : List Nat} {a b t h : Nat}
    (base : Base es L a b) (d : Nat → Nat) (da : d a ≤ h) (db : d b ≤ h)
    (cap : ∀ i ∈ a::b::L, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length + d i ≤ t+1)
    (g : Nat → Nat)
    (hg : ∀ i ∈ L, Area es L a (fun _ => True) i ∨ Area es L b (fun _ => True) i →
      min (2 - (edge es a i + edge es b i))
        (t - (ordinary es L i + h + edge es a i + edge es b i)) ≤ g i) :
    deg es a + deg es b + d a + d b ≤ h + h + 1 + (L.map g).sum := by
  rcases orient base with ready | ready
  · exact oriented_double base ready d da db cap g hg
  · have p : (b::a::L).Perm (a::b::L) := List.Perm.swap _ _ _
    have bound := oriented_double (t:=t) base.swap ready d db da
      (fun i hi => cap i (p.subset hi)) g (by
        intro i hi ha
        have := hg i hi ha.symm
        omega)
    omega

end RA.Grouped

