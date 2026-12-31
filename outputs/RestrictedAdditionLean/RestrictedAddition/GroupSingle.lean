import RestrictedAddition.GroupDefs

namespace RA.Grouped

/-- An unused label lets us apply the area lemmas without changing the history. -/
private theorem single_base {es : History} {L : List Nat} {v : Nat}
    (hi : inside (v::L) es) (hf : fresh es) (hd : (v::L).Nodup)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) (hc : CleanRows es L) :
    ∃ b, Pair.Base es L v b := by
  let b := (v::L).max (by simp) + 1
  have nb : b ∉ v::L := by
    intro h
    have bound := List.le_max_of_mem h
    unfold b at bound
    omega
  have pm : (b::v::L).Perm (v::b::L) := List.Perm.swap _ _ _
  refine ⟨b, ?_, hf, pm.nodup (List.nodup_cons.mpr ⟨nb,hd⟩), ho, hc⟩
  intro e he
  obtain ⟨x,y,ne⟩ := hi e he
  exact ⟨pm.subset (List.mem_cons_of_mem _ x),pm.subset (List.mem_cons_of_mem _ y),ne⟩

private theorem two_steps {x p v : Nat} {l s : History} (h : (x,p) ∈ l) :
    path x v (l ++ (p,v)::s) := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨rfl,pathOfEdge (by simp)⟩
    · exact .inl (ih h)

private theorem positive_count (L : List Nat) (g : Nat → Nat) :
    (L.filter fun i => decide (0 < g i)).length ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases h : 0 < g i <;> simp [h] <;> omega

/-- Each incoming operation at v beyond h is paid for by a distinct
ordinary row in its area. Only the credit on that area is needed. -/
theorem single {es : History} {L : List Nat} {v t h : Nat}
    (hi : inside (v::L) es) (hf : fresh es) (hd : (v::L).Nodup)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) (hc : CleanRows es L)
    (d : Nat → Nat) (ds : d v ≤ h)
    (cap : ∀ i ∈ v::L, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧
      S.length + d i ≤ t+1)
    (g : Nat → Nat)
    (hg : ∀ i ∈ L, Pair.Area es L v (fun _ => True) i →
      min (1 - Pair.edge es v i) (t - (ordinary es L i + h + Pair.edge es v i)) ≤ g i) :
    deg es v + d v ≤ h + (L.map g).sum := by
  classical
  obtain ⟨_,base⟩ := single_base hi hf hd ho hc
  obtain ⟨S,cover,sz⟩ := cap v List.mem_cons_self
  let A := Pair.Area es L v (fun _ => True)
  let E := L.filter fun x => decide (Pair.Ext L es A x)
  have none : v ∉ senders v es := fun e => (hi _ (mem_senders.mp e)).2.2 rfl
  have parent (x : Nat) (hx : x ∈ senders v es) : x ∈ L ∧ A x := by
    have e := mem_senders.mp hx
    have xl := (List.mem_cons.mp (hi _ e).1).resolve_left (hi _ e).2.2
    exact ⟨xl,Pair.area_parents xl trivial e⟩
  have count : deg es v ≤ Pair.num L A := by
    apply (senders_nodup hf v).length_le_of_subset
    intro x hx
    exact List.mem_filter.mpr ⟨(parent x hx).1,decide_eq_true (parent x hx).2⟩
  have nd : ((v::senders v es) ++ E).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨none,senders_nodup hf v⟩,
      (List.nodup_cons.mp hd).2.filter _, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨xl,ext⟩ := List.mem_filter.mp hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (List.nodup_cons.mp hd).1 xl
    · exact (of_decide_eq_true ext).1 (parent x hx).2
  have sub : (v::senders v es) ++ E ⊆ S := by
    intro x hx
    apply cover
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact pathRefl _ _
      · exact pathOfEdge (mem_senders.mp h)
    · obtain ⟨xl,ext⟩ := List.mem_filter.mp h
      obtain ⟨l,s,p,eq,_,_,e⟩ := Pair.area_ext base xl (of_decide_eq_true ext)
      rw [eq]
      exact two_steps e
  have bound := nd.length_le_of_subset sub
  rw [List.length_append,List.length_cons] at bound
  change deg es v + 1 + Pair.num L (Pair.Ext L es A) ≤ S.length at bound
  obtain ⟨B,bd,bs,bl,mark⟩ := Pair.mark base A (t-h)
  have pos : B ⊆ L.filter (fun i => decide (0 < g i)) := by
    intro i bi
    obtain ⟨ai,lt⟩ := mark i bi
    have credit := hg i (bs bi) ai
    have zero : Pair.edge es v i = 0 := by
      exact ite_eq_right (Pair.area_nosend base (fun _ => True) i (bs bi) ai)
    rw [zero] at credit
    change ordinary es L i < t-h at lt
    exact List.mem_filter.mpr ⟨bs bi,decide_eq_true (by omega)⟩
  have paid := Nat.le_trans (bd.length_le_of_subset pos) (positive_count L g)
  omega

end RA.Grouped
