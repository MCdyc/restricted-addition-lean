import RestrictedAddition.Direct
import RestrictedAddition.UniformCount
import RestrictedAddition.Clique

namespace RA

theorem sender_slots {n m i : Nat} {es : History} (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) (h : i < n) :
    (senders i es).length + 1 ≤ m ∧
    ((senders i es).length = m-1 →
      ∀ x, x ≠ i → path x i es → (x,i) ∈ es) := by
  obtain ⟨S,hc,hsize⟩ := hr i h
  have hd : (i :: senders i es).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,senders_nodup hf i⟩
    intro hx
    exact (hi (i,i) (mem_senders.mp hx)).2.2 rfl
  have sub : (i :: senders i es) ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · exact hc _ (pathRefl _ _)
    · exact hc _ (pathOfEdge (mem_senders.mp he))
  refine ⟨Nat.le_trans (hd.length_le_of_subset sub) hsize,?_⟩
  intro eq x ne p
  apply Classical.byContradiction
  intro lack
  have hd' : (x :: i :: senders i es).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,hd⟩
    exact fun hx => (List.mem_cons.mp hx).elim ne (fun h' => lack (mem_senders.mp h'))
  have hh := hd'.length_le_of_subset (List.cons_subset.mpr ⟨hc _ p,sub⟩)
  simp only [List.length_cons] at hh
  omega

def FullAt (n m : Nat) (es : History) (i : Nat) : Prop :=
  i < n ∧ (senders i es).length = m-1

theorem full_direct {n m : Nat} {es : History} (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) :
    DirectOn es (FullAt n m es) :=
  fun x _ _ hy => (sender_slots hi hf hr hy.1).2 hy.2 x

/-- Some m-1 distinct vertices have strictly fewer than m-1 inputs. -/
theorem many_nonfull {n m : Nat} {es : History} (hmn : m ≤ n)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    ∃ S : List Nat, S.Nodup ∧ S ⊆ List.range n ∧ m-1 ≤ S.length ∧
      ∀ i ∈ S, (senders i es).length < m-1 := by
  by_cases full : ∃ i, FullAt n m es i
  · obtain ⟨y,hy,src⟩ := source_of_direct hi hf (full_direct hi hf hr) full
    have sub : senders y es ⊆ List.range n := fun {_} h => (hi _ (mem_senders.mp h)).1
    refine ⟨senders y es, senders_nodup hf y, sub, Nat.le_of_eq hy.2.symm, ?_⟩
    intro i h
    have lt := List.mem_range.mp (sub h)
    have := (sender_slots hi hf hr lt).1
    have ne : (senders i es).length ≠ m-1 :=
      fun he => src i ⟨lt,he⟩ (mem_senders.mp h)
    omega
  · refine ⟨List.range n, List.nodup_range, List.Subset.refl _, by simp; omega, ?_⟩
    intro i h
    have lt := List.mem_range.mp h
    have := (sender_slots hi hf hr lt).1
    have ne : (senders i es).length ≠ m-1 := fun he => full ⟨i,lt,he⟩
    omega

/-- Uniform upper bound valid for any support cap, including m > n. -/
theorem uniform_gap {n m : Nat} {es : History} (hm : 0 < m)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    es.length ≤ unitBound n m + unitBound (m-1) (m-1) := by
  by_cases h : m ≤ n
  · obtain ⟨S,hd,sub,len,short⟩ := many_nonfull h hi hf hr
    exact uniform_loss_bound hm hi (fun i lt => by
      have := (sender_slots hi hf hr lt).1
      omega) hd sub len short h
  · have hcap : unitBound n m = unitBound n n := by
      unfold unitBound
      congr 1
      apply List.map_congr_left
      intro i hi'
      have := List.mem_range.mp hi'
      omega
    have p := pair_bound List.nodup_range hi hf
    rw [List.length_range] at p
    omega

end RA
