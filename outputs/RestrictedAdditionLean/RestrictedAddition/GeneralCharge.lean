import RestrictedAddition.QuadCharge

namespace RA.General
open Pair Grouped

private theorem sum_le {V : List Nat} {f g : Nat → Nat} (h : ∀ i ∈ V, f i ≤ g i) :
    (V.map f).sum ≤ (V.map g).sum := by
  induction V with
  | nil => simp
  | cons i V ih =>
    obtain ⟨hi,rest⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add hi (ih rest)

private theorem transpose (V W : List Nat) (p : Nat → Nat → Bool) :
    (V.map (fun x => (W.filter (p x)).length)).sum =
      (W.map (fun i => (V.filter (fun x => p x i)).length)).sum := by
  induction W with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons i W ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction V with
    | nil => simp
    | cons x V hs =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons] at hs ⊢
      split <;> (try simp only [List.length_cons]) <;> omega

/-- Distinct layers have distinct indices, so all indices in the
    half-open interval [s,t-o) fit in this row's credit. -/
private theorem indices {R : List Nat} (nd : R.Nodup) (s o t : Nat) :
    (R.filter (fun v => decide (s ≤ R.idxOf v ∧ o < t - R.idxOf v))).length ≤
    min (R.length - s) (t - (o + s)) := by
  let A := R.filter (fun v => decide (s ≤ R.idxOf v ∧ o < t - R.idxOf v))
  let j := fun v => R.idxOf v
  have idx : R.map j = List.range R.length := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    exact nd.idxOf_getElem i _
  have sub : (A.map j).Sublist (List.range R.length) := by
    rw [← idx]
    exact List.filter_sublist.map j
  let k := min (R.length - s) (t - (o + s))
  have bound : A.map j ⊆ List.range' s k := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    obtain ⟨vr,ok⟩ := List.mem_filter.mp hv
    have lim := List.idxOf_lt_length_of_mem vr
    obtain ⟨left,right⟩ := of_decide_eq_true ok
    refine List.mem_range'.mpr ⟨R.idxOf v - s,?_,?_⟩
    · unfold k
      omega
    · simp only [j,Nat.one_mul]
      omega
  have len := (sub.nodup List.nodup_range).length_le_of_subset bound
  simpa only [List.length_map,List.length_range'] using len

private theorem loose_pair {es : History} {L R : List Nat} {t : Nat}
    (w : Setup es L R t) (big : 2 ≤ R.length) : ∃ a b, Loose es L a b := by
  match R with
  | [] | [_] => simp at big
  | a::b::R =>
    refine ⟨a,b,fun e he => (w.hi e he).2.2,w.hf,?_,w.ho,w.hc⟩
    have nd : (a :: b :: (R ++ L)).Nodup := w.nd
    have sub : (a :: b :: L).Sublist (a :: b :: (R ++ L)) :=
      ((List.sublist_append_right R L).cons_cons b).cons_cons a
    exact sub.nodup nd

/-- The mark in layer v occupies index R.idxOf v at an ordinary
    receiver. Only indices between its two degree bounds are eligible. -/
theorem general_charge {es : History} {L R : List Nat} {t : Nat} {X : Nat → Pred}
    (w : Setup es L R t) (big : 2 ≤ R.length)
    (pt : ∀ v ∈ R, ∀ i ∈ L, X v i → sends es R i ≤ R.idxOf v) :
    (R.map (fun v => Tri.slots es L (X v) (t - R.idxOf v))).sum ≤
    (L.map (room es R t)).sum := by
  obtain ⟨a,b,base⟩ := loose_pair w big
  let p := fun v i => decide (sends es R i ≤ R.idxOf v ∧ ordinary es L i < t - R.idxOf v)
  have cap (v : Nat) (hv : v ∈ R) :
      Tri.slots es L (X v) (t - R.idxOf v) ≤ (L.filter (p v)).length := by
    obtain ⟨A,an,sub,len,mark⟩ := mark_loose base (X v) (t - R.idxOf v)
    unfold Tri.slots
    rw [← len]
    apply an.length_le_of_subset
    intro i hi
    obtain ⟨mem,ord⟩ := mark i hi
    exact List.mem_filter.mpr ⟨sub hi,decide_eq_true ⟨pt v hv i (sub hi) mem,ord⟩⟩
  have pay := room_step (A:=[]) (B:=R) (F:=[]) w (by simp)
  refine Nat.le_trans (sum_le cap) (Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) pay))
  rw [transpose R L p]
  apply sum_le
  intro i _
  simpa only [credit,List.length_nil,Nat.add_zero,show sends es [] i = 0 from rfl] using
    indices (List.nodup_append.mp w.nd).1 (sends es R i) (ordinary es L i) t

end RA.General

