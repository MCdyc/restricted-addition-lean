import RestrictedAddition.Short

namespace RA.Short
open Pair Grouped

variable {n h x y : Nat} {V L : List Nat} {es : History}

private theorem approach (p : path x y es) (ne : x ≠ y) :
    ∃ b, (b,y) ∈ es ∧ path x b es := by
  induction es generalizing x with
  | nil => exact (ne p).elim
  | cons e es ih =>
    rcases p with z | ⟨rfl,z⟩
    · obtain ⟨b,m,r⟩ := ih z ne
      exact ⟨b,List.mem_cons_of_mem _ m,.inl r⟩
    · by_cases eq : e.2 = y
      · exact ⟨e.1,by simp [← eq],pathRefl _ _⟩
      obtain ⟨b,m,r⟩ := ih z eq
      exact ⟨b,List.mem_cons_of_mem _ m,.inr ⟨rfl,r⟩⟩

private theorem sink (ord : L.Pairwise (fun i j => (j,i) ∉ es)) (non : L ≠ []) :
    ∃ i ∈ L, ∀ j ∈ L, i ≠ j → (i,j) ∉ es := by
  induction L with
  | nil => contradiction
  | cons a T ih =>
    by_cases empty : T = []
    · subst T
      exact ⟨a,List.mem_cons_self,fun j hj ne => (ne (List.mem_singleton.mp hj).symm).elim⟩
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨i,im,stop⟩ := ih tail empty
    refine ⟨i,List.mem_cons_of_mem _ im,?_⟩
    intro j jm ne
    rcases List.mem_cons.mp jm with rfl | hm
    · exact head _ im
    · exact stop _ hm ne

/-- Every direct sender to an overfull row reaches another direct
    sender, even when its own transfer is suppressed. -/
theorem high_relay (s : Short n V es h) (over : h < width V es y) (e : (x,y) ∈ es) :
    ∃ b, (b,y) ∈ es ∧ x ≠ b ∧ path x b (es.erase (x,y)) := by
  obtain ⟨hx,hy,ne⟩ := s.hi _ e
  have len : es.length = (es.erase (x,y)).length + 1 := by
    rw [List.length_erase_of_mem e]
    have := List.length_pos_of_mem e
    omega
  have keep := (s.robust _ List.erase_sublist len).2 _ hy over _ hx (pathOfEdge e)
  obtain ⟨b,edge,p⟩ := approach keep ne
  have nd : es.Nodup := List.Pairwise.imp (fun t => t.1) s.hf
  exact ⟨b,List.mem_of_mem_erase edge,fun eq => nd.not_mem_erase (eq.symm ▸ edge),p⟩

/-- A direct pair system has a sink. Thus any row exceeding the
    threshold has a hidden ordered pair among its direct senders. -/
theorem high_hidden (s : Short n V es h) (over : h < width V es y) :
    ∃ a b, (a,y) ∈ es ∧ (b,y) ∈ es ∧ a ≠ b ∧ path a b es ∧ (a,b) ∉ es := by
  apply Classical.byContradiction
  intro no
  have direct : DirectOn es (fun x => x ∈ senders y es) :=
    fun a b am bm ne p => Classical.byContradiction fun miss =>
      no ⟨a,b,mem_senders.mp am,mem_senders.mp bm,ne,p,miss⟩
  obtain ⟨T,perm,ord⟩ := direct_order s.hi s.hf direct (senders_nodup s.hf y)
  have non : T ≠ [] := by
    intro empty
    have sub : V.filter (fun i => reaches i y es) ⊆ [y] := by
      intro i im
      apply List.mem_singleton.mpr
      apply Classical.byContradiction
      intro ne
      have p := (reaches_spec _ _ _).mp (List.mem_filter.mp im).2
      obtain ⟨b,edge,_⟩ := approach p ne
      have bm := perm.mem_iff.mpr (mem_senders.mpr edge)
      simp [empty] at bm
    have small : width V es y ≤ 1 := List.Nodup.length_le_of_subset (s.nd.filter _) sub
    have := s.large
    omega
  obtain ⟨i,im,stop⟩ := sink ord non
  have m := perm.mem_iff.mp im
  obtain ⟨b,e,ne,p⟩ := s.high_relay over (mem_senders.mp m)
  have bm := mem_senders.mpr e
  exact stop b (perm.mem_iff.mpr bm) ne (direct i b m bm ne (pathMono List.erase_sublist p))

/-- The hidden pair ends at an exceptional sender. Its origin must be
    ordinary if the exceptional rows have no internal hidden pair. -/
theorem high_exception (s : Short n V es h) (over : h < width V es y) :
    ∃ b ∈ exceptions n es, (b,y) ∈ es ∧ ∃ a ∈ V, (a,y) ∈ es ∧ a ≠ b ∧
      path a b es ∧ (a,b) ∉ es ∧
      (indirect es (exceptions n es) = 0 → a ∉ exceptions n es) := by
  obtain ⟨a,b,am,bm,ne,p,miss⟩ := s.high_hidden over
  have hi : inside (List.range n) es :=
    fun e he => ⟨s.sub (s.hi _ he).1,s.sub (s.hi _ he).2.1,(s.hi _ he).2.2⟩
  have bn : b ∈ List.range n := s.sub (s.hi _ bm).1
  have be : b ∈ exceptions n es := by
    refine List.mem_filter.mpr ⟨bn,?_⟩
    simpa only [Bool.not_eq_true',← Bool.not_eq_true] using
      (show regular n es b ≠ true from fun eq =>
        miss ((regular_spec hi (List.mem_range.mp bn)).mp eq a ne p))
  exact ⟨b,be,bm,a,(s.hi _ am).1,am,ne,p,miss,
    fun zero ae => miss (Quad.clear_zero zero a ae b be ne p)⟩

theorem source_low (s : Short n V es h)
    (source : ∀ b ∈ exceptions n es, (b,y) ∉ es) : width V es y ≤ h := by
  apply Nat.le_of_not_lt
  intro over
  obtain ⟨b,be,e,_⟩ := s.high_exception over
  exact source b be e

/-- Each exceptional row above the threshold consumes a different
    operation internal to the exceptional set. The same counting argument
    applies to any larger set of rows. -/
theorem high_count (s : Short n V es h) {R : List Nat} (nd : R.Nodup)
    (sub : exceptions n es ⊆ R) :
    (R.filter (fun i => decide (h < width V es i))).length ≤ (induced es R).length := by
  have hi := Quad.inside_induced s.hi R
  rw [← degree_sum_on nd hi]
  have count (T : List Nat) (tr : T ⊆ R) :
      (T.filter (fun i => decide (h < width V es i))).length ≤
        (T.map (deg (induced es R))).sum := by
    induction T with
    | nil => simp
    | cons i T ih =>
      have tail := ih (fun _ a => tr (List.mem_cons_of_mem _ a))
      simp only [List.filter_cons,decide_eq_true_eq,List.map_cons,List.sum_cons]
      split
      · rename_i over
        obtain ⟨b,be,bm,_⟩ := s.high_exception over
        have bm' : (b,i) ∈ induced es R :=
          List.mem_filter.mpr ⟨bm,decide_eq_true ⟨sub be,tr List.mem_cons_self⟩⟩
        have pos : 0 < deg (induced es R) i := List.length_pos_of_mem (mem_senders.mpr bm')
        rw [List.length_cons]
        omega
      · omega
  exact count _ (List.Subset.refl _)

theorem high_four (s : Short n V es h) (four : (exceptions n es).length = 4)
    (zero : indirect es (exceptions n es) = 0) :
    (exceptions n es |>.filter (fun i => decide (h < width V es i))).length ≤ 3 :=
  Nat.le_trans (s.high_count (List.nodup_range.filter _) (List.Subset.refl _))
    (s.fewTransfers four zero)

end RA.Short
