import RestrictedAddition.LateCut
import RestrictedAddition.OrderSubset
import RestrictedAddition.Nonexceptional
import RestrictedAddition.MultiSlot

namespace RA

def CleanRows (es : History) (L : List Nat) : Prop :=
  ∀ x y, y ∈ L → x ≠ y → path x y es → (x,y) ∈ es

def localHistory (es : History) (L : List Nat) (v : Nat) : History :=
  es.filter fun e => decide (e.1 ∈ v :: L ∧ e.2 ∈ v :: L)

private theorem local_mem {es : History} {L : List Nat} {v : Nat} {e : Edge} :
    e ∈ localHistory es L v ↔ e ∈ es ∧ e.1 ∈ v::L ∧ e.2 ∈ v::L := by
  simp [localHistory]

private theorem path_ends {V : List Nat} {es : History} {x y : Nat}
    (hi : inside V es) (ne : x ≠ y) (h : path x y es) : x ∈ V ∧ y ∈ V := by
  induction es generalizing x with
  | nil => exact (ne h).elim
  | cons e es ih =>
    have ht : inside V es := fun f hf => hi f (List.mem_cons_of_mem _ hf)
    rcases h with p | ⟨rfl,p⟩
    · exact ih ht ne p
    · obtain ⟨hx,hy,_⟩ := hi e List.mem_cons_self
      refine ⟨hx,?_⟩
      by_cases q : e.2 = y
      · exact q ▸ hy
      · exact (ih ht q p).2

/-- B selects the early regular rows associated with an exceptional row v. -/
structure RowWitness (R L : List Nat) (es : History) (v : Nat) (B : List Nat) : Prop where
  nd : B.Nodup
  sub : B ⊆ L
  size : (senders v es).length - (R.length-1) = B.length
  misses : ∀ i ∈ B, (v,i) ∉ es
  boundary : ∀ i ∈ B, ∀ j ∈ senders i es, j ∈ L →
    (j ∈ B ∧ j ≠ i) ∨ (path j v es ∧ j ≠ v ∧ j ∉ senders v es)

theorem local_row_witness {R L : List Nat} {es : History} {v : Nat}
    (hi : inside (R ++ L) es) (hf : fresh es) (hd : (R ++ L).Nodup)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) (hc : ∀ x y, x ∈ v::L → y ∈ L → x ≠ y → path x y es → (x,y) ∈ es) (hv : v ∈ R) :
    ∃ B, RowWitness R L es v B := by
  let f := localHistory es L v
  have sl : f.Sublist es := List.filter_sublist
  have fi : inside (v::L) f := by
    intro e h
    obtain ⟨h',a,b⟩ := local_mem.mp h
    exact ⟨a,b,(hi e h').2.2⟩
  have ff : fresh f := List.Pairwise.sublist sl hf
  have ex : ExceptOne f v := by
    intro x y ne n p
    obtain ⟨a,b⟩ := path_ends fi n p
    exact local_mem.mpr ⟨hc x y a ((List.mem_cons.mp b).resolve_left ne) n (pathMono sl p),a,b⟩
  obtain ⟨_,nd,dis⟩ := List.nodup_append.mp hd
  have rank : IncreasesOff f v L.idxOf := by
    intro x y nx ny e
    obtain ⟨a,b,ne⟩ := fi _ e
    exact order_lt nd ho ((List.mem_cons.mp a).resolve_left nx)
      ((List.mem_cons.mp b).resolve_left ny) ne (sl.subset e)
  let A := (senders v es).filter fun i => decide (i ∈ L)
  have sub : A ⊆ L := fun {_} h => of_decide_eq_true (List.mem_filter.mp h).2
  have old (i : Nat) (h : i ∈ A) : BeforeSet f v i :=
    sender_before (local_mem.mpr ⟨mem_senders.mp (List.mem_filter.mp h).1,
      List.mem_cons_of_mem _ (sub h),List.mem_cons_self⟩)
  obtain ⟨B,bd,bs,be,bp⟩ :=
    first_few (P:=BeforeSet f v) (d:=(senders v es).length - (R.length-1)) nd
      ⟨A,(senders_nodup hf _).filter _,sub,core_count hi hf hd hv,old⟩
  refine ⟨B,bd,bs,be,?_,?_⟩
  · intro i bi e
    have ev : (v,i) ∈ f :=
      local_mem.mpr ⟨e,List.mem_cons_self,List.mem_cons_of_mem _ (bs bi)⟩
    exact (before_cut fi ff ex rank (bp i bi).1 ev
      (fun h => before_ne fi ff ex rank h rfl)).1 rfl
  · intro i bi j hj jl
    have e : (j,i) ∈ f := local_mem.mpr
      ⟨mem_senders.mp hj,List.mem_cons_of_mem _ jl,List.mem_cons_of_mem _ (bs bi)⟩
    by_cases h : BeforeSet f v j
    · exact .inl ((bp i bi).2 _ jl h
        (rank _ _ (dis v hv j jl).symm (dis v hv i (bs bi)).symm e))
    · obtain ⟨ne,p,_⟩ := before_cut fi ff ex rank (bp i bi).1 e h
      exact .inr ⟨pathMono sl p,ne,fun he =>
        h (old _ (List.mem_filter.mpr ⟨he,decide_eq_true jl⟩))⟩

theorem row_witness {R L : List Nat} {es : History} {v : Nat}
    (hi : inside (R ++ L) es) (hf : fresh es) (hd : (R ++ L).Nodup)
    (ho : L.Pairwise (fun x y => (y,x) ∉ es)) (hc : CleanRows es L) (hv : v ∈ R) :
    ∃ B, RowWitness R L es v B :=
  local_row_witness hi hf hd ho (fun x y _ => hc x y) hv

end RA
