import RestrictedAddition.HiddenPivot

namespace RA

variable {V : List Nat} {es : History} {x v : Nat}

/-- A route from x to v with a descending v-to-x return strictly
between its first and last operations. The last operation delivers x
to v for the first time. -/
def LockedRoute (x v : Nat) (fs : History) : Prop :=
  ∃ l m r : History, ∃ a b,
    fs = l ++ (x,a) :: (m ++ (b,v) :: r) ∧ path a b m ∧
    path v x m.reverse ∧ ¬path x v (l ++ (x,a) :: m)

private theorem window_via (a : via v x es) : path v x es := by
  induction es with
  | nil => contradiction
  | cons e s ih => exact Or.inl (a.elim ih And.right)

theorem window_pin {b : Nat}
    (abs : ¬path x v es) (hp : pinned x v (es ++ [(b,v)])) :
    ∃ l m : History, ∃ a, es = l ++ (x,a) :: m ∧ path a b m ∧ path v x m.reverse := by
  induction es with
  | nil => simp [pinned,via] at hp
  | cons e es ih =>
    rcases hp with h | ⟨eq,t,u⟩
    · obtain ⟨l,m,a,hl,p,r⟩ := ih (fun z => abs (.inl z)) h
      exact ⟨e::l,m,a,by rw [List.cons_append,hl],p,r⟩
    · have j := ((Quad.path_last.mp t).resolve_left (fun h => abs (.inr ⟨eq,h⟩))).2
      change via v x (es ++ [(b,v)]).reverse at u
      rw [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append] at u
      exact ⟨[],es,e.2,by simp [eq],j,u.elim window_via And.right⟩

private theorem change_prefix {p q r : History}
    (keep : ∀ i j, path i j p → path i j q) (i j : Nat)
    (h : path i j (p ++ r)) : path i j (q ++ r) := by
  have split : ∃ t, path i t p ∧ path t j r := by
    clear keep
    induction p generalizing i with
    | nil => exact ⟨i,rfl,h⟩
    | cons e p ih =>
      rcases h with a | ⟨eq,a⟩
      · obtain ⟨t,b,c⟩ := ih _ a
        exact ⟨t,.inl b,c⟩
      · obtain ⟨t,b,c⟩ := ih _ a
        exact ⟨t,.inr ⟨eq,b⟩,c⟩
  obtain ⟨t,a,b⟩ := split
  exact Pair.join_path (keep i t a) b

private theorem next_window {p q : History}
    (hi : inside V (p ++ q)) (hf : fresh (p ++ q))
    (ne : x ≠ v) (na : (x,v) ∉ p ++ q) (no : ¬path x v p) :
    ∃ f : History, f.Perm (p ++ q) ∧
      (∀ i j, path i j f → path i j (p ++ q)) ∧
      (¬path x v f ∨ LockedRoute x v f) := by
  induction q generalizing p with
  | nil => exact ⟨_,.refl _,fun _ _ h => h,.inl (by simpa)⟩
  | cons e q ih =>
    have eq : p ++ e :: q = (p ++ [e]) ++ q := by simp
    rw [eq] at hi hf na ⊢
    have step (a : History) (pm : a.Perm (p ++ [e]))
        (keep : ∀ i j, path i j a → path i j (p ++ [e])) (abs : ¬path x v a) :
        ∃ f : History, f.Perm ((p ++ [e]) ++ q) ∧
          (∀ i j, path i j f → path i j ((p ++ [e]) ++ q)) ∧
          (¬path x v f ∨ LockedRoute x v f) := by
      have ps := pm.append_right q
      have ins : inside V (a ++ q) := fun _ m => hi _ (ps.mem_iff.mp m)
      have fr : fresh (a ++ q) := by
        apply ps.symm.pairwise hf
        intro r s h
        exact ⟨Ne.symm h.1,fun g => h.2 (congrArg Prod.swap g.symm)⟩
      obtain ⟨f,t,u,b⟩ := ih ins fr (fun m => na (ps.mem_iff.mp m)) abs
      exact ⟨f,t.trans ps,fun i j h => change_prefix keep _ _ (u i j h),b⟩
    by_cases hp : path x v (p ++ [e])
    · obtain ⟨b,c⟩ := e
      obtain ⟨eqc,_⟩ := (Quad.path_last.mp hp).resolve_left no
      subst c
      by_cases lock : pinned x v (p ++ [(b,v)])
      · obtain ⟨l,m,a,u,w,z⟩ := window_pin no lock
        refine ⟨_,.refl _,fun _ _ h => h,.inr ⟨l,m,q,a,b,?_,w,z,?_⟩⟩
        · simp [u]
        · exact u ▸ no
      · have sub := List.sublist_append_left (p ++ [(b,v)]) q
        obtain ⟨a,h,_,_,keep,abs⟩ := unpin_hidden
          (fun _ m => hi _ (sub.subset m)) (List.Pairwise.sublist sub hf)
          ne (fun m => na (sub.subset m)) lock
        exact step a h keep abs
    · exact step _ (.refl _) (fun _ _ h => h) hp

/-- A reordering can either eliminate a hidden label or exhibit a
descending return internal to a single ascending route. -/
theorem ThinPeak.locked_route (p : ThinPeak V es h) (hx : x ∈ V) (hv : v ∈ V)
    (ne : x ≠ v) (na : (x,v) ∉ es) (yes : path x v es) :
    ∃ f : History, f.Perm es ∧
      (∀ i ∈ V, ∀ j ∈ V, path i j f ↔ path i j es) ∧ LockedRoute x v f := by
  obtain ⟨f,t,u,r⟩ := next_window (p:=[]) (q:=es) p.hi p.hf ne na ne
  have fi : inside V f := fun _ e => p.hi _ (t.mem_iff.mp e)
  have ff : fresh f := by
    apply t.symm.pairwise p.hf
    intro a b g
    exact ⟨Ne.symm g.1,fun z => g.2 (congrArg Prod.swap z.symm)⟩
  have keep := p.rigid f fi ff t.length_eq u
  exact ⟨f,t,fun i a j b => ⟨u i j,keep i a j b⟩,
    r.resolve_left (fun no => no (keep x hx v hv yes))⟩

end RA
