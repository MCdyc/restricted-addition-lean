import RestrictedAddition.PairDefs

namespace RA.Pair

private def withinL (L : List Nat) (s : History) :=
  s.filter fun e => decide (e.1 ∈ L ∧ e.2 ∈ L)

private theorem within_iff {L : List Nat} {s : History} {x y : Nat} :
    (x,y) ∈ withinL L s ↔ (x,y) ∈ s ∧ x ∈ L ∧ y ∈ L := by
  simp [withinL]

/-- Union of the ordinary predecessor cones in the suffix after each
selected ordinary parent sends to v. -/
def Area (es : History) (L : List Nat) (v : Nat) (I : Pred) : Pred :=
  fun x => ∃ l s p, es = l ++ (p,v)::s ∧ p ∈ L ∧ I p ∧ Back (withinL L s) p x

variable {es : History} {L : List Nat} {a b : Nat} {I : Pred} {x : Nat}

theorem area_parents (hx : x ∈ L) (hI : I x) (he : (x,a) ∈ es) :
    Area es L a I x := by
  obtain ⟨l,s,h⟩ := List.append_of_mem he
  exact ⟨l,s,x,h,hx,hI,.here⟩

theorem area_mono {J : Pred} (h : ∀ i, I i → J i) (hs : Area es L a I x) :
    Area es L a J x := by
  obtain ⟨l,s,p,e,hp,hI,hb⟩ := hs
  exact ⟨l,s,p,e,hp,h p hI,hb⟩

private theorem join_paths {l s : History} {y z : Nat}
    (h : path x y l) (k : path y z s) : path x z (l ++ s) := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    exact h.symm ▸ k
  | cons e l ih =>
    rw [path] at h
    exact h.imp ih (fun t => ⟨t.1, ih t.2⟩)

theorem back_mem {s : History} {p : Nat} (hp : p ∈ L)
    (h : Back (withinL L s) p x) : x ∈ L := by
  cases h with
  | here => exact hp
  | prev e _ => exact (within_iff.mp e).2.1

/-- A sender from outside the cone either sent to the parent before
the cut, or sent to a vertex of this cone after the cut. -/
theorem boundary {l s : History} {p z : Nat}
    (base : Loose es L a b) (e : es = l ++ (p,a)::s) (hp : p ∈ L)
    (h : Back (withinL L s) p x) (hx : x ∈ L) (he : (z,x) ∈ es)
    (hn : ¬ Back (withinL L s) p z) :
    (z,p) ∈ l ∨ ∃ y ∈ L, Back (withinL L s) p y ∧ (z,y) ∈ s := by
  have ha : a ∉ L := by
    intro h
    exact (List.nodup_cons.mp base.nd).1 (List.mem_cons_of_mem _ h)
  by_cases late : ∃ y ∈ L, Back (withinL L s) p y ∧ (z,y) ∈ s
  · exact .inr late
  apply Or.inl
  have early (i : Nat) (il : i ∈ L) (bi : Back (withinL L s) p i) (ei : (z,i) ∈ es) :
      (z,i) ∈ l := by
    rw [e] at ei
    rcases List.mem_append.mp ei with g | g
    · exact g
    rcases List.mem_cons.mp g with g | g
    · have eq : i = a := congrArg Prod.snd g
      exact (ha (eq ▸ il)).elim
    · exact (late ⟨i,il,bi,g⟩).elim
  induction h with
  | here => exact early p hx .here he
  | @prev x y xy back ih =>
    have zy : z ≠ y := fun h => hn (h.symm ▸ back)
    apply ih (back_mem hp back)
    apply base.hc _ _ (back_mem hp back) zy
    rw [e]
    exact join_paths (pathOfEdge (early x hx (.prev xy back) he))
      (show path x y ((p,a)::s) from .inl (pathOfEdge (within_iff.mp xy).1))

theorem area_ext_loose (base : Loose es L a b) (hx : x ∈ L)
    (he : Ext L es (Area es L a I) x) :
    ∃ l s p, es = l ++ (p,a)::s ∧ p ∈ L ∧ I p ∧ (x,p) ∈ l := by
  obtain ⟨hn,y,hyl,⟨l,s,p,e,hp,hI,h⟩,hy⟩ := he
  have no : ¬ Back (withinL L s) p x := fun g => hn ⟨l,s,p,e,hp,hI,g⟩
  rcases boundary base e hp h hyl hy no with k | ⟨z,hz,bz,k⟩
  · exact ⟨l,s,p,e,hp,hI,k⟩
  · exact (no (.prev (within_iff.mpr ⟨k,hx,hz⟩) bz)).elim

theorem area_cross_loose (base : Loose es L a b) (hn : ¬path b a es) (hx : x ∈ L)
    (hs : Area es L a I x) (he : (b,x) ∈ es) :
    ∃ l s p, es = l ++ (p,a)::s ∧ p ∈ L ∧ I p ∧
      ∃ z ∈ L, Area es L a I z ∧ (b,z) ∈ s := by
  obtain ⟨l,s,p,e,hp,hI,h⟩ := hs
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).1
  have no : ¬ Back (withinL L s) p b := fun k => hb (back_mem hp k)
  rcases boundary base e hp h hx he no with k | ⟨z,hz,bz,k⟩
  · exfalso
    apply hn
    rw [e]
    exact join_paths (pathOfEdge k)
      (pathOfEdge (show (p,a) ∈ (p,a)::s from List.mem_cons_self))
  · exact ⟨l,s,p,e,hp,hI,z,hz,⟨l,s,p,e,hp,hI,bz⟩,k⟩

private theorem back_order {l s : History} {p : Nat}
    (base : Loose es L a b) (e : es = l ++ (p,a)::s)
    (h : Back (withinL L s) p x) : L.idxOf x ≤ L.idxOf p := by
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).2
  induction h with
  | here => exact Nat.le_refl _
  | @prev x y xy _ ih =>
    obtain ⟨k,hx,hy⟩ := within_iff.mp xy
    have edge : (x,y) ∈ es := by rw [e]; simp [k]
    exact Nat.le_trans (Nat.le_of_lt (order_lt nd base.ho hx hy
      (base.hi _ edge) edge)) ih

theorem area_nosend_loose (base : Loose es L a b) (I : Pred) :
    NoSend L es a (Area es L a I) := by
  intro x hx hs he
  obtain ⟨l,s,p,e,hp,_,h⟩ := hs
  obtain ⟨ha,nd⟩ := List.nodup_cons.mp base.nd
  have no : ¬ Back (withinL L s) p a := fun k => ha (List.mem_cons_of_mem _ (back_mem hp k))
  have pa : (p,a) ∈ es := by rw [e]; simp
  have pne := base.hi _ pa
  rcases boundary base e hp h hx he no with k | ⟨z,hz,bz,k⟩
  · exact fresh_asymm base.hf pne pa (by rw [e]; simp [k])
  · have pz : p ≠ z := by
      intro eq
      subst z
      exact fresh_asymm base.hf pne pa (by rw [e]; simp [k])
    have pp : path p z es := by
      rw [e]
      exact join_paths (pathRefl p l)
        (show path p z ((p,a)::s) from .inr ⟨rfl,pathOfEdge k⟩)
    exact (Nat.not_lt_of_ge (back_order base e bz))
      (order_lt (List.nodup_cons.mp nd).2 base.ho hp hz pz (base.hc p z hz pz pp))

theorem area_ext (base : Base es L a b) (hx : x ∈ L)
    (he : Ext L es (Area es L a I) x) :
    ∃ l s p, es = l ++ (p,a)::s ∧ p ∈ L ∧ I p ∧ (x,p) ∈ l :=
  area_ext_loose base.loose hx he

theorem area_cross (base : Base es L a b) (hn : ¬path b a es) (hx : x ∈ L)
    (hs : Area es L a I x) (he : (b,x) ∈ es) :
    ∃ l s p, es = l ++ (p,a)::s ∧ p ∈ L ∧ I p ∧
      ∃ z ∈ L, Area es L a I z ∧ (b,z) ∈ s :=
  area_cross_loose base.loose hn hx hs he

theorem area_nosend (base : Base es L a b) (I : Pred) :
    NoSend L es a (Area es L a I) :=
  area_nosend_loose base.loose I

end RA.Pair
