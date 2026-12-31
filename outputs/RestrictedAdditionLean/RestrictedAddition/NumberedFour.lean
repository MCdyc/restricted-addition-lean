import RestrictedAddition.ReductionJoint
import RestrictedAddition.ActualRows

namespace RA
open Grouped

/-- Strict failure of the original uniform set bound with consecutive labels. -/
def UniformFailure (n h : Nat) (es : History) :=
  0 < h ∧ inside (List.range n) es ∧ fresh es ∧ RowBound n h es ∧ unitBound n h < es.length

def UniformFourFailure : Prop :=
  ∃ n h es, UniformFailure n h es ∧ (exceptions n es).length = 4 ∧
    indirect es (exceptions n es) = 0

def UniformReduction : Prop := ∀ n h es, UniformFailure n h es → UniformFourFailure

theorem UniformFailure.loss {n h : Nat} {es : History} (u : UniformFailure n h es) :
    Loss (List.range n) es h := by
  refine ⟨List.nodup_range,u.2.1,u.2.2.1,u.1,Nat.lt_of_not_ge ?_⟩
  exact fun ge => Nat.not_le_of_lt u.2.2.2.2 (Quad.use_rows u.2.1 u.2.2.2.1 ge)

namespace Numbered

private def to_indices (V : List Nat) (e : Edge) : Edge :=
  (V.idxOf e.1,V.idxOf e.2)

private theorem idx_inj {V : List Nat} {x y : Nat} (hx : x ∈ V) (hy : y ∈ V)
    (eq : V.idxOf x = V.idxOf y) : x = y := by
  have left : V[V.idxOf x]? = some x := by
    have h := List.idxOf_lt_length_of_mem hx
    rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
  have right : V[V.idxOf y]? = some y := by
    have h := List.idxOf_lt_length_of_mem hy
    rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
  rw [eq,right] at left
  exact (Option.some.inj left).symm

/-- Every path in the compressed history ending at the index of y
lifts to a path ending at y with the prescribed initial index. -/
private theorem lift_index_path {V : List Nat} {es : History} {i y : Nat}
    (hi : inside V es) (hy : y ∈ V)
    (h : path i (V.idxOf y) (es.map (to_indices V))) :
    ∃ x ∈ V, V.idxOf x = i ∧ path x y es := by
  induction es generalizing i with
  | nil => exact ⟨y,hy,h.symm,rfl⟩
  | cons e es ih =>
    have rest : inside V es := fun z hz => hi z (List.mem_cons_of_mem _ hz)
    obtain ⟨ha,hb,_⟩ := hi e List.mem_cons_self
    rcases h with hp | ⟨eq,hp⟩
    · obtain ⟨x,hx,hix,px⟩ := ih rest hp
      exact ⟨x,hx,hix,.inl px⟩
    · obtain ⟨x,hx,hix,px⟩ := ih rest hp
      have xb : x = e.2 := idx_inj hx hb hix
      exact ⟨e.1,ha,eq.symm,.inr ⟨rfl,xb ▸ px⟩⟩


theorem reindex {V : List Nat} {es : History} {m n : Nat}
    (u : Loss V es m) (sub : V ⊆ List.range n) (zero : rowOverflow V es m = 0)
    (four : (exceptions n es).length = 4) (z : indirect es (exceptions n es) = 0) :
    UniformFourFailure := by
  obtain ⟨nd,hi,hf,pos,bad⟩ := u
  have hr (i) (iv : i ∈ V) : ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m := by
    apply (width_spec nd hi iv).mp
    have eq := ((List.perm_cons_erase iv).map (fun i => width V es i - m)).sum_nat
    rw [List.map_cons,List.sum_cons] at eq
    unfold rowOverflow at zero
    omega
  let fs := es.map (to_indices V)
  have fi : inside (List.range V.length) fs := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,y,ne⟩ := hi f hf
    exact ⟨List.mem_range.mpr (List.idxOf_lt_length_of_mem x),
      List.mem_range.mpr (List.idxOf_lt_length_of_mem y),fun eq => ne (idx_inj x y eq)⟩
  have ff : fresh fs := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hf
    intro e f he hf old
    obtain ⟨a,b,_⟩ := hi e he
    obtain ⟨c,d,_⟩ := hi f hf
    exact ⟨fun eq => old.1 (Prod.ext (idx_inj a c (congrArg Prod.fst eq))
      (idx_inj b d (congrArg Prod.snd eq))),
      fun eq => old.2 (Prod.ext (idx_inj a d (congrArg Prod.fst eq))
      (idx_inj b c (congrArg Prod.snd eq)))⟩
  have fr : RowBound V.length m fs := by
    intro j hj
    have hy := List.getElem_mem (l:=V) hj
    obtain ⟨S,hc,hl⟩ := hr _ hy
    refine ⟨S.map (fun x => V.idxOf x),?_,by simpa using hl⟩
    intro i h
    have p : path i (V.idxOf V[j]) fs := by rw [nd.idxOf_getElem j hj]; exact h
    obtain ⟨x,_,ix,hx⟩ := lift_index_path hi hy p
    exact List.mem_map.mpr ⟨x,hc x hx,ix⟩
  have ok : UniformFailure V.length m fs := ⟨pos,fi,ff,fr,by simp only [fs,List.length_map]; omega⟩
  let I := (exceptions n es).map (fun x => V.idxOf x)
  obtain ⟨L,perm,clean⟩ := split_exceptions nd sub hi
  have orig : exceptions n es ⊆ V := fun _ x => perm.subset (List.mem_append_left L x)
  have mapped {x y : Nat} (e : (x,y) ∈ es) : (V.idxOf x,V.idxOf y) ∈ fs :=
    List.mem_map.mpr ⟨(x,y),e,rfl⟩
  have inc : exceptions V.length fs ⊆ I := by
    intro i hi'
    obtain ⟨im,ex⟩ := List.mem_filter.mp hi'
    have il := List.mem_range.mp im
    have iv := List.getElem_mem (l:=V) il
    rcases List.mem_append.mp (perm.symm.subset iv) with old|other
    · exact List.mem_map.mpr ⟨V[i],old,nd.idxOf_getElem i il⟩
    have reg : regular V.length fs i = true := by
      apply (regular_spec fi il).mpr
      intro j ne path'
      have y : path j (V.idxOf V[i]) fs := by rwa [nd.idxOf_getElem i il]
      obtain ⟨x,_,rfl,hx⟩ := lift_index_path hi iv y
      have diff : x ≠ V[i] := by rintro rfl; exact ne (nd.idxOf_getElem i il)
      simpa only [nd.idxOf_getElem i il] using mapped (clean x _ other diff hx)
    simp [reg] at ex
  have en : (exceptions V.length fs).Nodup := List.nodup_range.filter _
  have low := four_or_more_actual ok.loss (List.Subset.refl _)
  have high := en.length_le_of_subset inc
  rw [show I.length = 4 by simp [I,four]] at high
  refine ⟨V.length,m,fs,ok,by omega,Quad.indirect_clear en ?_⟩
  intro x hx y hy ne px
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (inc hx)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (inc hy)
  obtain ⟨c,hc,eq,pc⟩ := lift_index_path hi (orig hb) px
  have ca := idx_inj hc (orig ha) eq
  subst c
  exact mapped (Quad.clear_zero z a ha b hb (fun ab => ne (congrArg (fun x => V.idxOf x) ab)) pc)

end Numbered

theorem four_iff_uniform_failure : FourFailure ↔ UniformFourFailure := by
  constructor
  · intro u
    obtain ⟨n,V,g,h,b,sub,f,z,_⟩ := four_failure_exact u
    obtain ⟨m,W,a,k,c,sw,zero,eq,hid,_⟩ := Realize.actual_rows b sub
    exact Numbered.reindex c sw zero (by rw [eq,f]) (by rw [hid,z])
  · rintro ⟨n,h,g,b,f,z⟩
    exact four_failure_of_exact b.loss (List.Subset.refl _) f z

theorem reduction_iff_uniform_reduction : ReduceToFour ↔ UniformReduction := by
  constructor
  · exact fun r _ _ _ b => four_iff_uniform_failure.mp (r _ _ _ b.loss)
  · intro r V g h b
    apply Classical.byContradiction
    intro no
    have un : UniformSet := by
      intro n m es hp hi hf hr
      apply Nat.le_of_not_lt
      exact fun bad => no (four_iff_uniform_failure.mpr (r n m es ⟨hp,hi,hf,hr,bad⟩))
    exact Nat.not_le_of_lt b.2.2.2.2 (overflow_of_uniform un b.1 b.2.1 b.2.2.1 b.2.2.2.1)

/-- The requested implication, expressed directly with consecutive labels. -/
theorem uniform_reduction_iff_joint :
    UniformReduction ↔ (ObstructionToFour → UniformFourFailure) := by
  rw [← reduction_iff_uniform_reduction,reduction_iff_joint,four_iff_uniform_failure]

theorem compress_uniform {n h : Nat} {g : History} (b : UniformFailure n h g) :
    UniformFourFailure ∨ ∃ m W f k e j a L R t δ, Joint m W f k e j a L R t δ ∧
      W.length ≤ n ∧ R.length ≤ (exceptions n g).length := by
  rcases compress_to_four_or_joint b.loss with win | ⟨m,W,f,k,e,j,a,L,R,t,d,u,le,_⟩
  · exact .inl (four_iff_uniform_failure.mp win)
  rw [List.length_range] at le
  exact .inr ⟨m,W,f,k,e,j,a,L,R,t,d,u,le,u.localMin.le_actual b.loss (List.Subset.refl _)⟩

theorem uniform_four_or_small {n h : Nat} {g : History} (b : UniformFailure n h g)
    (few : (exceptions n g).length ≤ 4) :
    UniformFourFailure ∨ (g.length = unitBound n h + 1 ∧
      0 < indirect g (exceptions n g) ∧ indirect g (exceptions n g) ≤ 3 ∧
      ∀ x ∈ exceptions n g, (((exceptions n g).erase x).map (unseen g [x])).sum +
        unseen g ((exceptions n g).erase x) x ≤ 2) := by
  rcases compress_actual b.loss (List.Subset.refl _) with win | more | ⟨_,eq,rest⟩
  · exact .inl (four_iff_uniform_failure.mp win)
  · omega
  refine .inr ⟨?_,rest⟩
  have z := Realize.no_overflow (t:=h-1) List.nodup_range b.2.1 (g:=g)
    (by
      rw [Nat.sub_add_cancel b.1]
      exact fun i hi => b.2.2.2.1 i (List.mem_range.mp hi))
  rw [Nat.sub_add_cancel b.1] at z
  rw [z,List.length_range,Nat.add_zero] at eq
  exact eq

end RA
