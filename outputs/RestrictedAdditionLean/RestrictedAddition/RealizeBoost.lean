import RestrictedAddition.GroupDefs

namespace RA.Realize
open Grouped

/-- Before the original history starts, every distinguished row
sends its singleton label to every fresh auxiliary row. -/
def boost (R D : List Nat) : History :=
  R.flatMap (fun x => D.map (fun y => (x,y)))

variable {R D L : List Nat} {es : History} {a b x y t : Nat}

theorem boost_mem : (a,b) ∈ boost R D ↔ a ∈ R ∧ b ∈ D := by
  simp [boost]

theorem boost_length (R D : List Nat) :
    (boost R D).length = R.length * D.length := by
  simp [boost,List.length_flatMap,List.map_const',List.sum_replicate_nat]

private theorem boost_nodup (nr : R.Nodup) (nd : D.Nodup) : (boost R D).Nodup := by
  induction R with
  | nil => simp [boost]
  | cons a R ih =>
    obtain ⟨na,nr⟩ := List.nodup_cons.mp nr
    change (D.map (fun y => (a,y)) ++ boost R D).Nodup
    refine List.nodup_append.mpr ⟨?_,ih nr,?_⟩
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact nd.imp (fun h e => h (congrArg Prod.snd e))
    · intro e he f hf eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
      subst f
      exact na (boost_mem.mp hf).1

theorem boost_fresh (nd : (R++D).Nodup) : fresh (boost R D) := by
  obtain ⟨nr,nd,sep⟩ := List.nodup_append.mp nd
  have pairs (T : History) (n : T.Nodup) (sub : T ⊆ boost R D) : fresh T := by
    induction T with
    | nil => simp [fresh]
    | cons e T ih =>
      obtain ⟨i,j⟩ := e
      obtain ⟨out,n⟩ := List.nodup_cons.mp n
      obtain ⟨edge,sub⟩ := List.cons_subset.mp sub
      refine List.pairwise_cons.mpr ⟨?_,ih n sub⟩
      rintro ⟨u,v⟩ uv
      exact ⟨fun eq => out (eq.symm ▸ uv), fun eq =>
        sep i (boost_mem.mp edge).1 v (boost_mem.mp (sub uv)).2 (congrArg Prod.fst eq)⟩
  exact pairs _ (boost_nodup nr nd) (List.Subset.refl _)

theorem boost_path (nd : (R++D).Nodup) (p : path x y (boost R D)) :
    x = y ∨ (x ∈ R ∧ y ∈ D) := by
  have sep := (List.nodup_append.mp nd).2.2
  have go (T : History) (sub : T ⊆ boost R D) (z : Nat) (p : path z y T) :
      z = y ∨ (z ∈ R ∧ y ∈ D) := by
    induction T generalizing z with
    | nil => exact .inl p
    | cons e T ih =>
      obtain ⟨i,j⟩ := e
      obtain ⟨edge,rest⟩ := List.cons_subset.mp sub
      obtain ⟨ir,jd⟩ := boost_mem.mp edge
      rcases p with p | ⟨rfl,p⟩
      · exact ih rest _ p
      rcases ih rest j p with rfl | ⟨jr,_⟩
      · exact .inr ⟨ir,jd⟩
      · exact (sep j jr j jd rfl).elim
  exact go _ (List.Subset.refl _) x p

theorem boost_split (p : path x y (boost R D ++ es)) :
    ∃ z, path x z (boost R D) ∧ path z y es := by
  generalize boost R D = T at *
  induction T generalizing x with
  | nil => exact ⟨x,rfl,p⟩
  | cons e T ih =>
    rw [List.cons_append,path] at p
    rcases p with p | ⟨rfl,p⟩
    · obtain ⟨z,h,q⟩ := ih p
      exact ⟨z,.inl h,q⟩
    · obtain ⟨z,h,q⟩ := ih p
      exact ⟨z,.inr ⟨rfl,h⟩,q⟩


theorem boost_nd (nd : (D++(R++L)).Nodup) : (R++D).Nodup := by
  obtain ⟨dn,rn,dis⟩ := List.nodup_append.mp nd
  exact List.nodup_append.mpr ⟨(List.nodup_append.mp rn).1,dn,
    fun x hx y hy => (dis y hy x (List.mem_append_left _ hx)).symm⟩

/-- The initial transfers never reuse an unordered pair from the original
history, from the later transfers into L, or from a history within D. -/
theorem boost_disjoint (nd : (D++(R++L)).Nodup) (fr : fresh es)
    (types : ∀ e ∈ es, (e.1 ∈ R++L ∧ e.2 ∈ R++L) ∨ (e.1 ∈ D ∧ e.2 ∈ D++L)) :
    fresh (boost R D ++ es) := by
  obtain ⟨_,rn,dis⟩ := List.nodup_append.mp nd
  have sep := (List.nodup_append.mp rn).2.2
  refine List.pairwise_append.mpr ⟨boost_fresh (boost_nd nd),fr,?_⟩
  rintro ⟨i,j⟩ ij ⟨u,v⟩ uv
  obtain ⟨ir,jd⟩ := boost_mem.mp ij
  rcases types _ uv with ⟨ul,vl⟩ | ⟨du,dlv⟩
  · exact ⟨fun h => dis j jd v vl (congrArg Prod.snd h),
      fun h => dis j jd u ul (congrArg Prod.snd h)⟩
  · refine ⟨fun h => dis u du i (List.mem_append_left _ ir) (congrArg Prod.fst h).symm,?_⟩
    intro same
    have iv : i = v := congrArg Prod.fst same
    rcases List.mem_append.mp dlv with dv|lv
    · exact dis v dv i (List.mem_append_left _ ir) iv.symm
    · exact sep i ir v lv iv

private theorem endpoints {B : List Nat} (hi : inside B es) (p : path x y es) :
    x = y ∨ (x ∈ B ∧ y ∈ B) := by
  induction es generalizing x with
  | nil => exact .inl p
  | cons e es ih =>
    have rest := fun f h => hi f (List.mem_cons_of_mem e h)
    rcases p with p|⟨rfl,p⟩
    · exact ih rest p
    obtain ⟨a,b,_⟩ := hi _ List.mem_cons_self
    exact .inr ⟨a,(ih rest p).elim (fun eq => eq ▸ b) And.right⟩

theorem boost_setup (w : Setup es L R t) (nd : (D++(R++L)).Nodup) :
    inside (D++(R++L)) (boost R D ++ es) ∧ fresh (boost R D ++ es) ∧
    (boost R D ++ es).length = R.length * D.length + es.length ∧
    (∀ i ∈ R++L, ∀ x, path x i (boost R D ++ es) ↔ path x i es) ∧
    (∀ j ∈ D, ∀ x, path x j (boost R D ++ es) → x ∈ R ∨ x = j) := by
  have sep := (List.nodup_append.mp nd).2.2
  have nr := boost_nd nd
  refine ⟨?_,boost_disjoint nd w.hf (fun e he => .inl ⟨(w.hi e he).1,(w.hi e he).2.1⟩),
    by rw [List.length_append,boost_length],?_,?_⟩
  · rintro ⟨i,j⟩ e
    rcases List.mem_append.mp e with ij|ij
    · obtain ⟨ir,jd⟩ := boost_mem.mp ij
      have h := List.mem_append_left L ir
      exact ⟨List.mem_append_right _ h,List.mem_append_left _ jd,(sep j jd i h).symm⟩
    · obtain ⟨u,v,ne⟩ := w.hi _ ij
      exact ⟨List.mem_append_right _ u,List.mem_append_right _ v,ne⟩
  · intro i hi x
    refine ⟨?_,pathMono (List.sublist_append_right _ _)⟩
    intro p
    obtain ⟨z,q,r⟩ := boost_split p
    have zv := (endpoints w.hi r).elim (fun e => e.symm ▸ hi) And.left
    have eq := (boost_path nr q).resolve_right (fun h => sep z h.2 z zv rfl)
    exact eq.symm ▸ r
  · intro j hj x p
    obtain ⟨z,q,r⟩ := boost_split p
    have eq := (endpoints w.hi r).resolve_right (fun h => sep j hj j h.2 rfl)
    exact (boost_path nr q).elim (fun h => .inr (h.trans eq)) (fun h => .inl h.1)

end RA.Realize
