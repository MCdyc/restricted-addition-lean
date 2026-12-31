import RestrictedAddition.EarlyDefs

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

private theorem deg_split {R : List Nat} (w : Setup es L R t) (i : Nat) :
    deg es i = ordinary es L i + sends es R i := by
  let f := fun j => decide (j ∈ L)
  let S := (senders i es).filter (fun j => !f j)
  let T := R.filter (fun j => decide ((j,i) ∈ es))
  obtain ⟨nr,_,sep⟩ := List.nodup_append.mp w.nd
  have sn : S.Nodup := (senders_nodup w.hf i).filter _
  have tn : T.Nodup := nr.filter _
  have eq : S.length = T.length := by
    apply Nat.le_antisymm
    · apply sn.length_le_of_subset
      intro j hj
      obtain ⟨js,nl⟩ := List.mem_filter.mp hj
      have e := mem_senders.mp js
      have jr := (List.mem_append.mp (w.hi _ e).1).resolve_right (by simpa [f] using nl)
      exact List.mem_filter.mpr ⟨jr,decide_eq_true e⟩
    · apply tn.length_le_of_subset
      intro j hj
      obtain ⟨jr,e⟩ := List.mem_filter.mp hj
      have nl : j ∉ L := fun jl => sep _ jr _ jl rfl
      exact List.mem_filter.mpr ⟨mem_senders.mpr (of_decide_eq_true e),by simp [f,nl]⟩
  have len := (List.filter_append_perm f (senders i es)).length_eq
  rw [List.length_append] at len
  change (senders i es).length = ((senders i es).filter f).length + T.length
  rw [← eq]
  exact len.symm

private theorem deg_bound {R : List Nat} (w : Setup es L R t) (i : Nat) (hi : i ∈ L) :
    deg es i ≤ t := by
  obtain ⟨S,cover,len⟩ := w.cap i (List.mem_append.mpr (.inr hi))
  have nd : (i :: senders i es).Nodup := List.nodup_cons.mpr
    ⟨fun h => (w.hi _ (mem_senders.mp h)).2.2 rfl,senders_nodup w.hf i⟩
  have sub : i :: senders i es ⊆ S := List.cons_subset.mpr
    ⟨cover i (pathRefl _ _),fun {_} h => cover _ (pathOfEdge (mem_senders.mp h))⟩
  exact Nat.le_of_succ_le_succ (Nat.le_trans (nd.length_le_of_subset sub) len)

private theorem high_full (d : Data es L a b c t ab bc ca)
    (i : Nat) (hi : i ∈ L) (high : High es L t i) :
    ordinary es L i + sends es [a,b,c] i = t := by
  have split := deg_split d.r.setup i
  have lim := deg_bound d.r.setup i hi
  have fixed := d.r.fixed i hi
  unfold Flexible room at fixed
  change ¬(0 < min (3 - sends es [a,b,c] i) (t - deg es i) ∧
    min (3 - sends es [a,b,c] i) (t - deg es i) < 3 - sends es [a,b,c] i) at fixed
  unfold High at high
  omega

/-- All free exceptional senders are marked on low rows. High rows are
    full, so no sender can be marked there. -/
private theorem mark_count {N : Marks} (d : Data es L a b c t ab bc ca)
    (m : Allocation es L [a,b,c] t N) {v : Nat} (hv : v ∈ [a,b,c]) :
    takeCount L N v = num L (M es L t v) := by
  classical
  unfold takeCount num
  congr 1
  apply List.filter_congr
  intro i hi
  have split := deg_split d.r.setup i
  have size := m.size i hi
  change (N i).length = min (3 - sends es [a,b,c] i) (t - deg es i) at size
  have iff : v ∈ N i ↔ M es L t v i := by
    constructor
    · intro h
      refine ⟨?_,m.avoid i hi v h⟩
      apply Nat.le_of_not_gt
      intro high
      have := high_full d i hi high
      have pos := List.length_pos_of_mem h
      omega
    · rintro ⟨low,miss⟩
      apply Classical.byContradiction
      intro absent
      let free := [a,b,c].filter (fun j => !(decide ((j,i) ∈ es)))
      have eq : sends es [a,b,c] i + free.length = 3 := by
        simpa only [List.length_append,sends,free,List.length_cons,List.length_nil] using
          (List.filter_append_perm (fun j => decide ((j,i) ∈ es)) [a,b,c]).length_eq
      have sub : v::N i ⊆ free := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact List.mem_filter.mpr ⟨hv,by simp [miss]⟩
        · exact List.mem_filter.mpr ⟨m.sub i hi h,by simp [m.avoid i hi j h]⟩
      have bound := (List.nodup_cons.mpr ⟨absent,m.nd i hi⟩).length_le_of_subset sub
      rw [List.length_cons] at bound
      unfold Low at low
      omega
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using iff

open Classical in
private noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

private theorem step (i : Nat) (L : List Nat) (X : Pred) :
    num (i::L) X = bit (X i) + num L X := by
  classical
  by_cases h : X i <;> simp [bit,num,h,Nat.add_comm]

private theorem known_split (es : History) (L : List Nat) (v : Nat) :
    num L (Knows es v) = num L (Parents es v) + num L (D es v) := by
  induction L with
  | nil => simp [num]
  | cons i L ih =>
    by_cases e : (i,v) ∈ es
    · simp [num,Knows,Parents,D,e,pathOfEdge e] at ih ⊢
      omega
    · by_cases p : path i v es <;> simp [num,Knows,Parents,D,e,p] at ih ⊢ <;> omega

private theorem join_le (V : List Nat) (es : History) (L : List Nat) (t v : Nat) :
    num V (J es L t v) ≤ num V (M es L t v) + num V (D es v) := by
  induction V with
  | nil => simp [num]
  | cons i V ih =>
    rw [step, step i V (M es L t v), step i V (D es v)]
    have le : bit (J es L t v i) ≤ bit (M es L t v i) + bit (D es v i) := by
      unfold J bit
      split <;> split <;> split <;> grind
    omega

/-- The direct senders and indirect-only labels partition each row.
    The contribution of the row's own label is included in the last term. -/
private theorem budget {R : List Nat} (w : Setup es L R t) {v : Nat} (hv : v ∈ R) :
    deg es v + num L (D es v) + num R (D es v) ≤ t+1 := by
  have bound := Tri.known_count w hv
  rw [known_split,known_split] at bound
  rw [Tri.degree_count w]
  omega

theorem score (d : Data es L a b c t ab bc ca) : Score es L a b c t := by
  have w := d.r.setup
  obtain ⟨N,m⟩ := allocate w
  have top := d.r.peak N m
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have ha : a ∈ [a,b,c] := by simp
  have hb : b ∈ [a,b,c] := by simp
  have hc : c ∈ [a,b,c] := by simp
  have ea := top.rest a ha nd.1.2
  have eb := top.rest b hb nd.2
  have ec := top.top
  rw [mark_count d m ha] at ea
  rw [mark_count d m hb] at eb
  rw [mark_count d m hc] at ec
  simp only [List.length_cons,List.length_nil] at ea eb ec
  have self (v : Nat) : (v,v) ∉ es := fun h => (w.hi _ h).2.2 rfl
  have own (v : Nat) : D es v v := ⟨pathRefl _ _,self v⟩
  have ba : ¬D es a b := fun h => d.r.ba h.1
  have ac : ¬D es c a := fun h => d.r.ac h.1
  have ab' : ¬D es b a := fun h => h.2 (d.r.onlyAB h.1)
  have bc' : ¬D es c b := fun h => h.2 (d.r.onlyBC h.1)
  have ca' : ¬D es a c := fun h => h.2 (d.r.onlyCA h.1)
  have cb : D es b c := d.r.reverse
  have da : num [a,b,c] (D es a) = 1 := by
    rw [step,step,step]
    simp [bit,num,own,ba,ca']
  have db : num [a,b,c] (D es b) = 2 := by
    rw [step,step,step]
    have yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
    rw [yes (own b),yes cb]
    simp [bit,num,ab']
  have dc : num [a,b,c] (D es c) = 1 := by
    rw [step,step,step]
    simp [bit,num,own,ac,bc']
  refine ⟨high_full d,?_,?_,?_,?_,?_⟩
  · have bound := budget w ha
    have join := join_le L es L t a
    omega
  · have bound := budget w hb
    omega
  · have bound := budget w hc
    omega
  · have count := Tri.degree_count w b
    have zero : num [a,b,c] (Parents es b) = 0 := by simp [num,Parents,self,d.miss,d.r.reverse.2]
    omega
  · have count := Tri.degree_count w c
    have absent : (a,c) ∉ es := fun e => d.r.ac (pathOfEdge e)
    have le : num [a,b,c] (Parents es c) ≤ 1 := by
      by_cases h : (b,c) ∈ es <;> simp [num,Parents,self,absent,h]
    omega

end RA.Early
