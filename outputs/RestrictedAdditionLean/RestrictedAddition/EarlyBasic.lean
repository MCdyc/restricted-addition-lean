import RestrictedAddition.EarlyDefs

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

/-- With two missing exceptional senders, at most one remains. -/
private theorem sends_one {v w i : Nat} (hv : v ∈ [a,b,c]) (hw : w ∈ [a,b,c])
    (ne : v ≠ w) (vi : (v,i) ∉ es) (wi : (w,i) ∉ es) :
    sends es [a,b,c] i ≤ 1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals try exact (ne rfl).elim
  all_goals simp [sends,List.filter_cons,vi,wi] <;> split <;> simp

/-- The reverse cone of an input is contained in the topological
    prefix ending at its root. -/
private theorem cone_rank {s : History} {p i : Nat}
    (ord : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → rank L i < rank L j)
    (sub : s ⊆ es)
    (h : Back (s.filter fun e => decide (e.1 ∈ L ∧ e.2 ∈ L)) p i) :
    rank L i ≤ rank L p := by
  induction h with
  | here => exact Nat.le_refl _
  | @prev x y e _ ih =>
    simp only [List.mem_filter,decide_eq_true_eq] at e
    exact Nat.le_trans (Nat.le_of_lt (ord x e.2.1 y e.2.2 (sub e.1))) ih

theorem basic (d : Data es L a b c t ab bc ca) (s : Score es L a b c t) :
    Basic es L a b c t := by
  have w := d.r.setup
  have nd := (List.nodup_append.mp w.nd).2.1
  obtain ⟨lab,_,lbc,lcb⟩ := Tour.loose_triple (D:=[]) (a:=a) (b:=b) (c:=c) w (List.Perm.refl _)
  have aux (v : Nat) (hv : v ∈ [a,b,c]) : ∃ u, Loose es L v u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨_,lab⟩
    · exact ⟨_,lbc⟩
    · exact ⟨_,lcb⟩
  have avoid (v : Nat) (hv : v ∈ [a,b,c]) : NoSend L es v (Zone es L v) := by
    obtain ⟨_,loose⟩ := aux v hv
    exact area_nosend_loose loose _
  have ord (i : Nat) (hi : i ∈ L) (j : Nat) (hj : j ∈ L) (e : (i,j) ∈ es) :
      rank L i < rank L j := order_lt nd w.ho hi hj (w.hi _ e).2.2 e
  refine ⟨?_,?_,?_,avoid,?_,ord,?_,?_⟩
  · intro i _ high _ _ _
    unfold High at high
    omega
  · intro i hi high v hv u hu ne vi ui
    have := s.full i hi high
    have := sends_one hv hu ne vi ui
    omega
  · intro i hi high ai bi ci
    have eq := s.full i hi high
    simp [sends,ai,bi,ci] at eq
    omega
  · intro v hv x hx zone i hi ix
    by_cases inside : Zone es L v i
    · by_cases low : Low es L t i
      · exact .inr (.inl ⟨low,avoid v hv i hi inside⟩)
      · exact .inl ⟨inside,Nat.lt_of_not_ge low⟩
    · obtain ⟨_,loose⟩ := aux v hv
      obtain ⟨u,r,p,eq,_,_,ip⟩ := area_ext_loose loose hi ⟨inside,x,hx,zone,ix⟩
      refine .inr (.inr ⟨?_, fun e => inside (area_parents hi trivial e)⟩)
      rw [eq]
      exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)
  · intro v _ p _ i _ root
    obtain ⟨u,r,q,eq,_,rfl,back⟩ := root
    exact cone_rank (s:=r) ord (by rw [eq]; intro e he; simp [he]) back
  · intro i _
    unfold ordinary num
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup ((senders_nodup w.hf i).filter _) (nd.filter _)).mpr
    intro x
    simp only [List.mem_filter,decide_eq_true_eq,mem_senders]
    exact and_comm

end RA.Early
