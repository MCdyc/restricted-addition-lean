import RestrictedAddition.UniformFull

namespace RA

/-- A single exceptional receiver. No condition is placed on paths ending
there. Every other receiver knows only its direct senders and itself. -/
def ExceptOne (es : History) (v : Nat) : Prop :=
  ∀ x y, y ≠ v → x ≠ y → path x y es → (x,y) ∈ es

/-- Static predecessors of p in the suffix. The order along this chain
is unrestricted. It is the position of the entire suffix that matters. -/
inductive Back (s : History) (p : Nat) : Nat → Prop where
  | here : Back s p p
  | prev {x y} : (x,y) ∈ s → Back s p y → Back s p x

/-- Take the union, over every p → v, of the static predecessors of p
using only edges later than that transfer. -/
def BeforeSet (es : History) (v x : Nat) : Prop :=
  ∃ l s p, es = l ++ (p,v)::s ∧ Back s p x

theorem sender_before {es : History} {p v : Nat} (h : (p,v) ∈ es) :
    BeforeSet es v p := by
  obtain ⟨l,s,he⟩ := List.append_of_mem h
  exact ⟨l,s,p,he,.here⟩

private theorem path_join {l s : History} {x y z : Nat} (h : path x y l) (k : path y z s) :
    path x z (l ++ s) := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    exact h.symm ▸ k
  | cons e l ih =>
    rw [path] at h
    exact h.imp ih (fun t => ⟨t.1, ih t.2⟩)

def IncreasesOff (es : History) (v : Nat) (r : Nat → Nat) : Prop :=
  ∀ x y, x ≠ v → y ≠ v → (x,y) ∈ es → r x < r y

/-- A suffix chain from v would force a chord p → y against the order. -/
theorem back_rank {l s es : History} {p v x : Nat} {V : List Nat} {r : Nat → Nat}
    (he : es = l ++ (p,v)::s) (hi : inside V es) (hf : fresh es)
    (hc : ExceptOne es v) (ho : IncreasesOff es v r)
    (h : Back s p x) : x ≠ v ∧ r x ≤ r p := by
  subst es
  have pv : (p,v) ∈ l ++ (p,v)::s := by simp
  have ne : p ≠ v := (hi _ pv).2.2
  induction h with
  | here => exact ⟨ne,Nat.le_refl _⟩
  | @prev x y e _ ih =>
    have xy : (x,y) ∈ l ++ (p,v)::s := by simp [e]
    have xv : x ≠ v := by
      intro eq
      subst x
      have py : p ≠ y := by
        intro ey
        subst y
        exact fresh_asymm hf ne pv xy
      have pp : path p y (l ++ (p,v)::s) :=
        path_join (pathRefl p l) (show path p y ((p,v)::s) from .inr ⟨rfl,pathOfEdge e⟩)
      have := ho p y ne ih.1 (hc p y ih.1 py pp)
      omega
    exact ⟨xv,Nat.le_trans (Nat.le_of_lt (ho x y xv ih.1 xy)) ih.2⟩

theorem before_ne {es : History} {v x : Nat} {V : List Nat} {r : Nat → Nat}
    (hi : inside V es) (hf : fresh es) (hc : ExceptOne es v)
    (ho : IncreasesOff es v r) (hx : BeforeSet es v x) : x ≠ v := by
  obtain ⟨_,_,_,he,h⟩ := hx
  exact (back_rank he hi hf hc ho h).1

private theorem cross_back {l s es : History} {p v x z : Nat} {V : List Nat} {r : Nat → Nat}
    (he : es = l ++ (p,v)::s) (hi : inside V es) (hf : fresh es)
    (hc : ExceptOne es v) (ho : IncreasesOff es v r)
    (h : Back s p x) (e : (z,x) ∈ es) (hz : ¬ BeforeSet es v z) :
    (z,p) ∈ l := by
  have early (a : Nat) (ha : Back s p a) (ea : (z,a) ∈ es) : (z,a) ∈ l := by
    have neq := (back_rank he hi hf hc ho ha).1
    rw [he] at ea
    rcases List.mem_append.mp ea with k | k
    · exact k
    rcases List.mem_cons.mp k with k | k
    · exact (neq (congrArg Prod.snd k)).elim
    · exact (hz ⟨l,s,p,he,.prev k ha⟩).elim
  induction h with
  | here => exact early _ .here e
  | @prev x y xy back ih =>
    have ny := (back_rank he hi hf hc ho back).1
    have zy : z ≠ y := fun eq => hz ⟨l,s,p,he,eq.symm ▸ back⟩
    apply ih
    apply hc _ _ ny zy
    rw [he]
    exact path_join (pathOfEdge (early _ (.prev xy back) e))
      (show path x y ((p,v)::s) from .inl (pathOfEdge xy))

/-- The external senders into BeforeSet are distinct from v and are
indirect labels at v. In particular v never sends into BeforeSet. -/
theorem before_cut {es : History} {v x z : Nat} {V : List Nat} {r : Nat → Nat}
    (hi : inside V es) (hf : fresh es) (hc : ExceptOne es v)
    (ho : IncreasesOff es v r) (hx : BeforeSet es v x)
    (e : (z,x) ∈ es) (hz : ¬ BeforeSet es v z) :
    z ≠ v ∧ path z v es ∧ z ∉ senders v es := by
  obtain ⟨l,s,p,he,h⟩ := hx
  have hzp := cross_back he hi hf hc ho h e hz
  have notin : z ∉ senders v es := fun ht => hz (sender_before (mem_senders.mp ht))
  subst es
  have pv : (p,v) ∈ l ++ (p,v)::s := by simp
  have zp : (z,p) ∈ l ++ (p,v)::s := List.mem_append.mpr (.inl hzp)
  refine ⟨?_,path_join (pathOfEdge hzp)
    (pathOfEdge (show (p,v) ∈ (p,v)::s from List.mem_cons_self)),notin⟩
  intro eq
  subst z
  exact fresh_asymm hf (hi _ pv).2.2 pv zp

end RA
