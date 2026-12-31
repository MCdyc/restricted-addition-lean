import RestrictedAddition.PairBound
import RestrictedAddition.LocalTriple

namespace RA

private theorem append_single {n m v : Nat} {es : History} {R : List Nat}
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (hv : v ∈ List.range n) (closed : ∀ x y, (x,y) ∈ es → y ∈ [v] → x ∈ R ++ [v])
    (prev : (R.map (fun i => (senders i es).length)).sum ≤ unitBound R.length m) :
    ((R++[v]).map (fun i => (senders i es).length)).sum ≤ unitBound (R++[v]).length m := by
  have inc : senders v es ⊆ R := by
    intro x hx
    have e := mem_senders.mp hx
    rcases List.mem_append.mp (closed x v e (by simp)) with h | h
    · exact h
    · exact ((hi _ e).2.2 (List.mem_singleton.mp h)).elim
  have bound := (senders_nodup hf v).length_le_of_subset inc
  have cap := (sender_slots hi hf hr (List.mem_range.mp hv)).1
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    List.length_append,List.length_singleton]
  unfold unitBound at prev ⊢
  rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  omega

/-- Peel off a terminal component. All incoming edges to the remainder
still originate there. Labels from other components need not be direct. -/
theorem components_bound {n m : Nat} {V : List Nat} {es : History}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (no : ¬InternalTriple n es) (hd : V.Nodup) (sub : V ⊆ List.range n)
    (closed : ∀ x y, (x,y) ∈ es → y ∈ V → x ∈ V) :
    (V.map (fun i => (senders i es).length)).sum ≤ unitBound V.length m := by
  induction len : V.length using Nat.strongRecOn generalizing V with
  | ind k ih =>
    by_cases empty : V = []
    · subst V; simp at len; subst k; simp
    obtain ⟨R,B,p,ne,order,same⟩ := last_component es hd empty
    have dd := p.symm.nodup hd
    obtain ⟨dr,db,_⟩ := List.nodup_append.mp dd
    have sr : R ⊆ V := fun _ h => p.subset (List.mem_append.mpr (.inl h))
    have sb : B ⊆ V := fun _ h => p.subset (List.mem_append.mpr (.inr h))
    have old : ∀ x y, (x,y) ∈ es → y ∈ R → x ∈ R := by
      intro x y e hy
      exact (List.mem_append.mp (p.symm.subset (closed x y e (sr hy)))).resolve_right
        (fun hx => order _ hx _ hy e)
    have eq := p.length_eq
    rw [List.length_append] at eq
    have small : R.length < k := by
      have pos : 0 < B.length := by cases B with | nil => contradiction | cons => simp
      omega
    have prev := ih R.length small dr (fun {_} h => sub (sr h)) old rfl
    have bs : B ⊆ List.range n := fun _ h => sub (sb h)
    have bc : ∀ x y, (x,y) ∈ es → y ∈ B → x ∈ R ++ B :=
      fun x y he hy => p.symm.subset (closed x y he (sb hy))
    rw [← (p.map (fun i => (senders i es).length)).sum_nat,←len,←p.length_eq]
    by_cases big : 2 ≤ B.length
    · obtain ⟨a,b,W,perm,hc⟩ := split_internal hi db bs same no big
      exact Pair.append_pair hm hi hf hr dd bs bc perm hc prev
    · match B with
      | [] => contradiction
      | [v] => exact append_single hi hf hr (bs (by simp)) bc prev
      | _::_::_ => simp at big

/-- Arbitrarily many exceptional rows are allowed globally. In each static
strongly connected component at most two must remain exceptional internally. -/
theorem uniform_components {n m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (no : ¬InternalTriple n es) : es.length ≤ unitBound n m := by
  have h := components_bound hm hi hf hr no List.nodup_range (List.Subset.refl _)
    (fun x y e _ => (hi _ e).1)
  rw [List.length_range] at h
  rw [count_senders (n:=n) (fun e he => List.mem_range.mp (hi e he).2.1)]
  exact h

theorem uniform_no_triple {n m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (no : ¬Triple n es) : es.length ≤ unitBound n m :=
  uniform_components hm hi hf hr (fun h => no (internal_triple hi h))

theorem at_most_two {n m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (few : (exceptions n es).length ≤ 2) : es.length ≤ unitBound n m :=
  uniform_no_triple hm hi hf hr (fun h => Nat.not_le_of_lt (by omega) (triple_size h))

end RA
