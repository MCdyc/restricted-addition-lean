import RestrictedAddition.SpireRegions

namespace RA.Spire
open Pair Gate Grouped Tail

abbrev Top (es : History) (L : List Nat) (a : Nat) (I : Pred) (l : History) :=
  Area es L a (fun p => I p ∧ (p,a) ∈ l)

abbrev Rest (es : History) (L : List Nat) (a : Nat) (I : Pred) (l : History) :=
  Area es L a (fun p => I p ∧ (p,a) ∉ l)

def Guard (es : History) (L : List Nat) (a b : Nat) (I : Pred) :=
  ∀ p ∈ L, I p → ∀ u v : History, es = u ++ (p,a)::v → (b,p) ∉ u

structure Extra (es : History) (L : List Nat) (a b : Nat) (I F : Pred) (l : History) : Prop where
  pass : Cargo es L a (fun p => I p ∧ (p,a) ∈ l) F
  ban : NoSend L es b (Rest es L a I l)

variable {es l k s : History} {L : List Nat} {a b c d x : Nat} {I J F G : Pred}

theorem part {i : Nat} (inside : Area es L a I i) (l : History) :
    Top es L a I l i ∨ Rest es L a I l i := by
  obtain ⟨u,r,p,e,hp,sel,walk⟩ := inside
  by_cases q : (p,a) ∈ l
  · exact .inl ⟨u,r,p,e,hp,⟨sel,q⟩,walk⟩
  · exact .inr ⟨u,r,p,e,hp,⟨sel,q⟩,walk⟩

theorem guard_of_forbid (no : ¬path b a es) : Guard es L a b I := by
  intro p _ _ u v eq bp
  apply no
  rw [eq]
  exact join_path (pathOfEdge bp) (pathOfEdge List.mem_cons_self)

theorem guard_before (hf : fresh es) (eq : es = l ++ (c,d)::s) (no : ¬path b d es) :
    Guard es L c b (Parents l c) := by
  intro p _ sel u v cut bp
  have fl : fresh (l ++ (c,d)::s) := eq ▸ hf
  have sub := earlier_prefix fl (eq.symm.trans cut) sel
  have rc : path b c (u ++ [(p,c)]) :=
    join_path (pathOfEdge bp) (pathOfEdge List.mem_cons_self)
  apply no
  rw [eq]
  exact join_path (pathMono sub rc) (pathOfEdge List.mem_cons_self)

/-- An incoming hit on the part after the extra cut can be moved to
    the suffix. The guard excludes paths through an earlier input. -/
private theorem extra_at (ab : Loose es L a b) (safe : Guard es L a b I)
    (bound : ∀ i ∈ L, Ext L es (Area es L b J) i → G i)
    (eq : es = l ++ (a,x)::s) (hx : x ∈ L) (p : Area es L b J x)
    (last : NoSend L s b (Area es L a I)) :
    Extra es L a b I (fun i => Area es L b J i ∨ G i) l := by
  refine ⟨?_,?_⟩
  · intro y hy sel
    exact aim ab hx p bound (cut_cargo ab.hf eq) y hy sel.2
  · intro i hi area bi
    obtain ⟨u,v,r,e,hr,⟨sel,np⟩,walk⟩ := area
    have away := (List.nodup_cons.mp (List.nodup_cons.mp ab.nd).2).1
    obtain ⟨z,hz,bz,send⟩ := (boundary ab e hr walk hi bi
      (fun h => away (back_mem hr h))).resolve_left (safe r hr sel u v e)
    have fl : fresh (l ++ (a,x)::s) := eq ▸ ab.hf
    have mem : (r,a) ∈ l ++ (a,x)::s := by rw [← eq,e]; simp
    have after := later_suffix fl (eq.symm.trans e) ((List.mem_append.mp mem).resolve_left np) send
    have ne : b ≠ a := fun h => (List.nodup_cons.mp ab.nd).1 (by simp [h])
    exact last z hz ⟨u,v,r,e,hr,sel,bz⟩ ((List.mem_cons.mp after).resolve_left (by simp [ne]))

/-- The last contact between two selected families decides which one
    to split. In the absence of contacts the first part can be empty. -/
theorem duel (ab : Loose es L a b) (sa : Guard es L a b I) (sb : Guard es L b a J)
    (ea : ∀ i ∈ L, Ext L es (Area es L a I) i → F i)
    (eb : ∀ i ∈ L, Ext L es (Area es L b J) i → G i) :
    (∃ l, Extra es L a b I (fun i => Area es L b J i ∨ G i) l) ∨
    (∃ l, Extra es L b a J (fun i => Area es L a I i ∨ F i) l) := by
  have ba : Loose es L b a :=
    ⟨ab.hi,ab.hf,(List.Perm.swap b a L).nodup ab.nd,ab.ho,ab.hc⟩
  let test := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Area es L b J e.2) ∨ (e.1 = b ∧ Area es L a I e.2))
  rcases last_match test es with none | ⟨u,v,⟨q,x⟩,cut,⟨hx,h⟩,last⟩
  · refine .inl ⟨[],?_,?_⟩
    · exact fun _ _ sel => (List.not_mem_nil sel.2).elim
    · intro i hi area bi
      exact none _ bi ⟨hi,.inr ⟨rfl,area_mono (I:=fun p => I p ∧ (p,a) ∉ ([] : History))
        (fun _ h => h.1) area⟩⟩
  change q = a ∧ Area es L b J x ∨ q = b ∧ Area es L a I x at h
  rcases h with ⟨rfl,zb⟩ | ⟨rfl,za⟩
  · exact .inl ⟨u,extra_at ab sa eb cut hx zb
      (fun _ hi ar bi => last _ bi ⟨hi,.inr ⟨rfl,ar⟩⟩)⟩
  · exact .inr ⟨u,extra_at ba sb ea cut hx za
      (fun _ hi ar ai => last _ ai ⟨hi,.inl ⟨rfl,ar⟩⟩)⟩

theorem fork (ab : Loose es L a b) (r : Slice es L a b l (Knows es b))
    (e : Extra es L a c (Parents l a) F k) :
    Fork es L a b c F (Top es L a (Parents l a) k) (Rest es L a (Parents l a) k)
      (Late es L a l) := by
  let I : Pred := fun i => Parents l a i ∧ (i,a) ∈ k
  let J : Pred := fun i => Parents l a i ∧ (i,a) ∉ k
  have cp : Control es L a I (fun i => path i b es ∧ F i) := by
    apply control ab
    intro p hp sel u v eq i hi ip
    exact ⟨r.pass p hp sel.1 u v eq i hi ip,e.pass p hp sel u v eq i hi ip⟩
  have cq : Control es L a J (Knows es b) := by
    apply control ab
    intro p hp sel
    exact r.pass p hp sel.1
  refine ⟨?_,cp.2,cq.2,fun _ hi ext => crosses ab hi ext,?_,r.ban,e.ban⟩
  · intro i hi edge
    by_cases prior : Parents l a i
    · by_cases x : (i,a) ∈ k
      · exact .inl (cp.1 i hi edge ⟨prior,x⟩)
      · exact .inr (.inl (cq.1 i hi edge ⟨prior,x⟩))
    · exact .inr (.inr ⟨area_parents hi prior edge,pathOfEdge edge⟩)
  · rintro i hi (p|p|p) <;> exact area_nosend_loose ab _ i hi p

end RA.Spire
