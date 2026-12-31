import RestrictedAddition.RemainingFour

namespace RA.Grouped

private theorem map_bound {V : List Nat} {u v : Nat → Nat} (h : ∀ i ∈ V, u i ≤ v i) :
    (V.map u).sum ≤ (V.map v).sum := by
  induction V with
  | nil => simp
  | cons i V ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- The ordinary and distinguished senders are disjoint subsets of
    the incoming edges. -/
private theorem sender_floor {g : History} {B L : List Nat}
    (nd : (B++L).Nodup) (hf : fresh g) (i : Nat) :
    ordinary g L i + sends g B i ≤ deg g i := by
  let X := (senders i g).filter (fun j => decide (j ∈ L))
  let Y := B.filter (fun j => decide ((j,i) ∈ g))
  obtain ⟨bn,_,sep⟩ := List.nodup_append.mp nd
  have hn : (X++Y).Nodup := by
    refine List.nodup_append.mpr ⟨(senders_nodup hf i).filter _,bn.filter _,?_⟩
    intro x hx y hy eq
    exact sep _ (List.mem_filter.mp hy).1 _ (of_decide_eq_true (List.mem_filter.mp hx).2) eq.symm
  have sub : X++Y ⊆ senders i g := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (List.mem_filter.mp h).1
    · exact mem_senders.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  have le := hn.length_le_of_subset sub
  rw [List.length_append] at le
  exact le

/-- Pad ordinary rows to their full capacity or by all of A, whichever
    comes first. Each padded ordinary row has at most its original credit
    left, and each row of A contributes at most one mark per member of B. -/
theorem pad_score {g : History} {A B L : List Nat} {t k : Nat} {d : Nat → Nat}
    (nd : (A++(B++L)).Nodup) (hi : inside (B++L) g) (hf : fresh g)
    (hc : CleanRows g L) (short : A.length ≤ t+1) (ds : ∀ i ∈ B, d i ≤ A.length)
    (cap : ∀ i ∈ B++L, ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧ S.length + d i ≤ t+1)
    (localBound : ∀ fs T, Setup fs T B t →
      (B.map (deg fs)).sum ≤ (T.map (room fs B t)).sum + k) :
    (B.map (fun i => deg g i + d i)).sum ≤ B.length*A.length + k +
      (L.map (credit g L B [] A.length t)).sum := by
  let u (i : Nat) := if i ∈ B then d i else min A.length (t - deg g i)
  have bl := (List.nodup_append.mp nd).2.1
  have sep := (List.nodup_append.mp bl).2.2
  have us (i : Nat) (_ : i ∈ B++L) : u i ≤ A.length := by
    unfold u
    split
    · exact ds i ‹i ∈ B›
    · exact Nat.min_le_left _ _
  have uc (i : Nat) (h : i ∈ B++L) :
      ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧ S.length + u i ≤ t+1 := by
    by_cases ib : i ∈ B
    · simpa only [u,ite_eq_left ib] using cap i h
    have il := (List.mem_append.mp h).resolve_left ib
    obtain ⟨S,cover,len⟩ := cap i h
    have hn : (i::senders i g).Nodup := List.nodup_cons.mpr
      ⟨fun e => (hi _ (mem_senders.mp e)).2.2 rfl,senders_nodup hf i⟩
    have sub : i::senders i g ⊆ S := List.cons_subset.mpr
      ⟨cover i (pathRefl _ _),fun {_} e => cover _ (pathOfEdge (mem_senders.mp e))⟩
    have lim := hn.length_le_of_subset sub
    refine ⟨i::senders i g,?_,?_⟩
    · intro x px
      apply List.mem_cons.mpr
      by_cases e : x = i
      · exact .inl e
      · exact .inr (mem_senders.mpr (hc x i il e px))
    · rw [List.length_cons] at lim ⊢
      simp only [u,ite_eq_right ib,deg]
      omega
  obtain ⟨fs,fi,ff,fr,p,clean,⟨tail,eq,stop⟩,_,du⟩ :=
    pad_rows nd hi hf short us uc (R:=B) (List.Perm.refl _) hc
  obtain ⟨T,w,perm,_,_⟩ := local_setup (Nat.succ_pos t) fi ff fr nd p clean
  have bound := localBound fs T w
  have left : B.map (deg fs) = B.map (fun i => deg g i + d i) := by
    apply List.map_congr_left
    intro i ib
    rw [du i (List.mem_append_left L ib)]
    simp [u,ib]
  rw [left,(perm.map (room fs B t)).sum_nat,List.map_append,List.sum_append] at bound
  have a : (A.map (room fs B t)).sum ≤ B.length * A.length := by
    have lim := map_bound (V:=A) (u:=room fs B t) (v:=fun _ => B.length) (by
      intro i _
      unfold room
      omega)
    simpa only [List.map_const',List.sum_replicate_nat,Nat.mul_comm] using lim
  have l : (L.map (room fs B t)).sum ≤ (L.map (credit g L B [] A.length t)).sum := by
    apply map_bound
    intro i il
    have ib : i ∉ B := fun e => sep _ e _ il rfl
    have same : sends fs B i = sends g B i := by
      unfold sends
      congr 1
      apply List.filter_congr
      intro x xb
      simp [eq,stop x (List.mem_append_left L xb) i]
    have lo := sender_floor bl hf i
    unfold room credit
    rw [same,du i (List.mem_append_right B il),show sends g [] i = 0 from rfl]
    simp only [u,ite_eq_right ib]
    omega
  omega

/-- Truncate a long prefix to the capacity. Every offset still fits,
    and neither the original nor the truncated prefix leaves any credit
    when the original prefix exceeds that capacity. -/
theorem pad_score_any {g : History} {A B L : List Nat} {t k : Nat} {d : Nat → Nat}
    (nd : (A++(B++L)).Nodup) (hi : inside (B++L) g) (hf : fresh g)
    (hc : CleanRows g L) (ds : ∀ i ∈ B, d i ≤ A.length)
    (cap : ∀ i ∈ B++L, ∃ S : List Nat, (∀ x, path x i g → x ∈ S) ∧ S.length + d i ≤ t+1)
    (localBound : ∀ fs T, Setup fs T B t →
      (B.map (deg fs)).sum ≤ (T.map (room fs B t)).sum + k) :
    (B.map (fun i => deg g i + d i)).sum ≤ B.length*A.length + k +
      (L.map (credit g L B [] A.length t)).sum := by
  let P := A.take (t+1)
  have len : P.length = min (t+1) A.length := List.length_take
  have nd' : (P++(B++L)).Nodup :=
    ((List.take_sublist (t+1) A).append_right (B++L)).nodup nd
  have ds' (i : Nat) (ib : i ∈ B) : d i ≤ P.length := by
    obtain ⟨_,_,lim⟩ := cap i (List.mem_append_left L ib)
    have := ds i ib
    omega
  have same : credit g L B [] P.length t = credit g L B [] A.length t := by
    funext i
    unfold credit
    omega
  have bound := pad_score nd' hi hf hc (by omega) ds' cap localBound
  rw [same] at bound
  have mul := Nat.mul_le_mul_left B.length (show P.length ≤ A.length by omega)
  omega

end RA.Grouped

