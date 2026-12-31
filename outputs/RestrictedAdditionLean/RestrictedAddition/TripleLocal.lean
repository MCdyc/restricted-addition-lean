import RestrictedAddition.TripleArithmetic
import RestrictedAddition.TripleScore
import RestrictedAddition.PadScore

namespace RA.Grouped

variable {es : History} {L R A B : List Nat} {t k x y z : Nat} {M : Marks}

/-- Projection with an arbitrary correction for labels from A. This pays
    for any subset B for which a local score inequality is available. -/
theorem subscore (w : Setup es L R t) (m : Allocation es L R t M)
    (p : (A++B).Perm R)
    (pay : ∀ fs T, Setup fs T B t →
      (B.map (deg fs)).sum ≤ (T.map (room fs B t)).sum + k)
    {d f : Nat → Nat}
    (ds : ∀ y ∈ B, d y ≤ A.length)
    (eq : ∀ y ∈ B, f y = deg (Pair.induced es (B++L)) y + d y)
    (cap : ∀ i ∈ B++L, ∃ S : List Nat, (∀ u, path u i (Pair.induced es (B++L)) → u ∈ S) ∧
      S.length + d i ≤ t+1)
    (ord : ∀ i ∈ L, ordinary (Pair.induced es (B++L)) L i = ordinary es L i)
    (hc : CleanRows (Pair.induced es (B++L)) L)
    (hi : inside (B++L) (Pair.induced es (B++L))) :
    (B.map f).sum ≤ B.length*A.length + k + (B.map (takeCount L M)).sum := by
  have sl : (Pair.induced es (B++L)).Sublist es := List.filter_sublist
  have nd : (A++(B++L)).Nodup := by
    rw [← List.append_assoc]
    exact (p.append_right L).symm.nodup w.nd
  have cost := pad_score_any nd hi (List.Pairwise.sublist sl w.hf) hc ds cap pay
  have same : L.map (credit (Pair.induced es (B++L)) L B [] A.length t) =
      L.map (credit es L B [] A.length t) := by
    apply List.map_congr_left
    intro i il
    have side : sends (Pair.induced es (B++L)) B i = sends es B i := by
      unfold sends
      congr 1
      apply List.filter_congr
      intro b hb
      simp [Pair.induced,hb,il]
    unfold credit
    rw [side,ord i il]
    rfl
  rw [same] at cost
  rw [List.map_congr_left eq]
  exact Nat.le_trans cost (Nat.add_le_add_left (local_cover w m p) _)

/-- The triple need not span any direct edges. -/
theorem mark_three (w : Setup es L R t) (m : Allocation es L R t M)
    (sm : 3 ≤ t)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    deg es x + deg es y + deg es z + 6 ≤
      3*R.length + takeCount L M x + takeCount L M y + takeCount L M z := by
  obtain ⟨A,p⟩ := Tri.three_last hx hy hz xy xz yz
  have len := p.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have fit : Fits es L [x,y,z] [] A.length A.length := by simp [Fits,sends]
  obtain ⟨d,ds,eq,cap,ord,hc,hi⟩ :=
    project w (by simpa using p : (A++[x,y,z]++[]).Perm R) fit
  have h := subscore w m p (fun _ _ h => triple_score h rfl sm)
    (f:=deg es) ds eq cap ord hc hi
  simp only [List.length_cons,List.length_nil,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil] at h
  omega

theorem allocation_triples (w : Setup es L R t) (m : Allocation es L R t M)
    (sm : 3 ≤ t) (large : 3 ≤ R.length) :
    (R.map (deg es)).sum + 2*R.length ≤ R.length*R.length + (L.map (room es R t)).sum ∧
    ((R.map (deg es)).sum + 2*R.length = R.length*R.length + (L.map (room es R t)).sum →
      (∀ x ∈ R, deg es x + 2 = R.length + takeCount L M x) ∨ R.length ≤ 4) := by
  have h := triple_arithmetic (f:=deg es) (g:=takeCount L M)
    (List.nodup_append.mp w.nd).1 rfl large (fun _ => mark_one w m)
    (fun _ hx _ hy => mark_two w m hx hy) (fun _ hx _ hy _ hz => mark_three w m sm hx hy hz)
  rw [allocation_sum w m] at h
  exact h

end RA.Grouped
