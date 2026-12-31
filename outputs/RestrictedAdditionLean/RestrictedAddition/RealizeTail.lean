import RestrictedAddition.RealizeBoost
import RestrictedAddition.AttachBlock

namespace RA.Realize
open Grouped

variable {es : History} {D L R : List Nat} {t : Nat} {d : Nat → Nat}

/-- A chosen initial segment of D sends to each ordinary row. -/
def fan (D L : List Nat) (d : Nat → Nat) : History :=
  L.flatMap fun i => (D.take (d i)).map fun x => (x,i)

theorem fan_mem {x i : Nat} : (x,i) ∈ fan D L d ↔ i ∈ L ∧ x ∈ D.take (d i) := by
  simp only [fan,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,y,hy,rfl,rfl⟩
    exact ⟨ha,hy⟩
  · rintro ⟨hi,hx⟩
    exact ⟨i,hi,x,hx,rfl,rfl⟩

theorem fan_length (ds : ∀ i ∈ L, d i ≤ D.length) : (fan D L d).length = (L.map d).sum := by
  induction L with
  | nil => simp [fan]
  | cons i T ih =>
    have tail := ih (fun j hj => ds j (List.mem_cons_of_mem _ hj))
    change ((D.take (d i)).map (fun x => (x,i)) ++ fan D T d).length = _
    rw [List.length_append,List.length_map,List.length_take,Nat.min_eq_left
      (ds i List.mem_cons_self),tail,List.map_cons,List.sum_cons]

theorem fan_fresh (d : Nat → Nat) (nd : (D++L).Nodup) : fresh (fan D L d) := by
  obtain ⟨hd,hl,sep⟩ := List.nodup_append.mp nd
  apply List.Pairwise.imp_of_mem (R := (· ≠ ·))
  · rintro ⟨a,b⟩ ⟨x,y⟩ he hg ne
    exact ⟨ne,fun eq => sep a (List.take_subset _ _ (fan_mem.mp he).2)
      y (fan_mem.mp hg).1 (congrArg Prod.fst eq)⟩
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun ne eq => ne (congrArg Prod.fst eq)) ((List.take_sublist (d i) D).nodup hd))
  · refine List.Pairwise.imp ?_ hl
    intro i j ne e he g hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hg
    exact fun eq => ne (congrArg Prod.snd eq)

private theorem fan_types (D L R : List Nat) (d : Nat → Nat) :
    ∀ e ∈ fan D L d, e.1 ∈ D ∧ e.2 ∈ R++L := by
  rintro ⟨x,i⟩ m
  obtain ⟨iL,xD⟩ := fan_mem.mp m
  exact ⟨List.take_subset _ _ xD,List.mem_append_right R iL⟩

private theorem tail_structure {q : History} (w : Setup es L R t)
    (nd : (D++(R++L)).Nodup) (qi : inside D q) (qf : fresh q) (d : Nat → Nat) :
    inside (D++(R++L)) (boost R D ++ (es ++ fan D L d ++ q)) ∧
      fresh (boost R D ++ (es ++ fan D L d ++ q)) := by
  obtain ⟨hd,_,sep⟩ := List.nodup_append.mp nd
  have hl := (List.nodup_append.mp w.nd).2.1
  have dl : (D++L).Nodup := List.nodup_append.mpr
    ⟨hd,hl,fun i hi j hj => sep i hi j (List.mem_append_right R hj)⟩
  have fx := fan_types D L R d
  obtain ⟨hi,hf,_⟩ := attach_structure nd w.hi fx qi w.hf (fan_fresh d dl) qf
  constructor
  · rintro ⟨x,i⟩ m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨xr,id⟩ := boost_mem.mp m
      have xb := List.mem_append_left L xr
      exact ⟨List.mem_append_right D xb,List.mem_append_left _ id,(sep i id x xb).symm⟩
    exact hi _ m
  · apply boost_disjoint nd hf
    intro e he
    rcases List.mem_append.mp he with h|qq
    · rcases List.mem_append.mp h with ee|ff
      · exact .inl ⟨(w.hi _ ee).1,(w.hi _ ee).2.1⟩
      · exact .inr ⟨(fx _ ff).1,List.mem_append_right D (fan_mem.mp ff).1⟩
    exact .inr ⟨(qi _ qq).1,List.mem_append_left L (qi _ qq).2.1⟩

private theorem origin {V : List Nat} {x i : Nat}
    (hi : inside V es) (iv : i ∈ V) (p : path x i es) : x ∈ V := by
  induction es with
  | nil => exact (show x = i from p).symm ▸ iv
  | cons e es ih =>
    rcases p with a | ⟨rfl,_⟩
    · exact ih (fun z hz => hi z (List.mem_cons_of_mem _ hz)) a
    · exact (hi _ List.mem_cons_self).1

/-- Realize a prescribed number of auxiliary transfers at each ordinary
    row. Distinguished rows see no change. A positive auxiliary transfer
    can bring all distinguished labels, but only its own auxiliary label. -/
theorem tail_plus (w : Setup es L R t) (nd : (D++(R++L)).Nodup)
    (ds : ∀ i ∈ L, d i ≤ D.length) :
    ∃ g : History, inside (D++(R++L)) g ∧ fresh g ∧
      g.length = R.length * D.length + es.length + (L.map d).sum + unitBound D.length D.length ∧
      (∀ i ∈ D, ∀ x, path x i g → x ∈ D++R) ∧
      (∀ i ∈ R, ∀ x, path x i g → path x i es) ∧
      (∀ i ∈ L, ∀ x, path x i g → path x i es ∨ (0 < d i ∧ x ∈ R ++ D.take (d i))) ∧
      (∀ e ∈ es, e ∈ g) ∧ CleanRows g D ∧
      (∀ i ∈ L, ∀ x ∈ D.take (d i), (x,i) ∈ g) := by
  obtain ⟨hd,_,sep⟩ := List.nodup_append.mp nd
  have rl := (List.nodup_append.mp w.nd).2.2
  have rd := boost_nd nd
  obtain ⟨q,qi,qf,qc,ql⟩ := prefix_clique hd
  rw [degree_sum_on hd qi] at ql
  have fx := fan_types D L R d
  obtain ⟨gi,gf⟩ := tail_structure w nd qi qf d
  let g := boost R D ++ (es ++ fan D L d ++ q)
  have via (i : Nat) (ib : i ∈ R++L) (x : Nat) (p : path x i g) :
      path x i es ∨ (i ∈ L ∧ 0 < d i ∧ x ∈ R ++ D.take (d i)) := by
    obtain ⟨z,left,right⟩ := boost_split p
    rcases attach_to_block nd w.hi fx qi ib right with old|edge
    · have zb := origin w.hi ib old
      have eq := (boost_path rd left).resolve_right (fun h => sep z h.2 z zb rfl)
      exact .inl (eq.symm ▸ old)
    · obtain ⟨il,zd⟩ := fan_mem.mp edge
      have pos := List.length_pos_of_mem zd
      rw [List.length_take] at pos
      refine .inr ⟨il,by omega,List.mem_append.mpr ?_⟩
      rcases boost_path rd left with rfl|h
      · exact .inr zd
      · exact .inl h.1
  refine ⟨g,gi,gf,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [g,List.length_append,boost_length,fan_length ds,ql,Nat.add_assoc]
  · intro i id x p
    obtain ⟨z,left,right⟩ := boost_split p
    have zp := attach_to_prefix nd w.hi fx qi id right
    rcases boost_path rd left with rfl|h
    · exact List.mem_append_left _ (origin qi id zp)
    · exact List.mem_append_right _ h.1
  · intro i ir x p
    exact (via i (List.mem_append_left L ir) x p).resolve_right (fun h => rl i ir i h.1 rfl)
  · intro i il x p
    exact (via i (List.mem_append_right R il) x p).imp_right And.right
  · intro e he
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ he))
  · intro x i id ne p
    obtain ⟨z,left,right⟩ := boost_split p
    rcases boost_path rd left with rfl|h
    · have zp := attach_to_prefix nd w.hi fx qi id right
      exact List.mem_append_right _ (List.mem_append_right _ (qc _ _ id ne zp))
    · exact List.mem_append_left _ (boost_mem.mpr ⟨h.1,id⟩)
  · intro i il x xd
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (fan_mem.mpr ⟨il,xd⟩)))

theorem tail (w : Setup es L R t) (nd : (D++(R++L)).Nodup)
    (ds : ∀ i ∈ L, d i ≤ D.length) :
    ∃ g : History, inside (D++(R++L)) g ∧ fresh g ∧
      g.length = R.length * D.length + es.length + (L.map d).sum + unitBound D.length D.length ∧
      (∀ i ∈ D, ∀ x, path x i g → x ∈ D++R) ∧
      (∀ i ∈ R, ∀ x, path x i g → path x i es) ∧
      (∀ i ∈ L, ∀ x, path x i g → path x i es ∨ (0 < d i ∧ x ∈ R ++ D.take (d i))) := by
  obtain ⟨g,gi,gf,gl,dd,rr,ll,_⟩ := tail_plus w nd ds
  exact ⟨g,gi,gf,gl,dd,rr,ll⟩

end RA.Realize


