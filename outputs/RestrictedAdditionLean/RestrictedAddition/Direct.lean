import RestrictedAddition.BridgeDefs

namespace RA

/-- Every distinct label arriving from S to a vertex in S also occurs as
a direct sender. Labels outside S impose no condition. -/
def DirectOn (es : History) (S : Nat → Prop) : Prop :=
  ∀ x y, S x → S y → x ≠ y → path x y es → (x,y) ∈ es

theorem fresh_asymm {es : History} (hf : fresh es) {x y : Nat}
    (hne : x ≠ y) (h : (x,y) ∈ es) : (y,x) ∉ es := by
  intro hr
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hf
    rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp hr with hr | hr
    · exact hne (congrArg Prod.fst (h.trans hr.symm))
    · exact (hp _ hr).2 h.symm
    · exact (hp _ h).2 hr.symm
    · exact ih ht h hr

/-- At the first internal edge a → b, any b → z is later. DirectOn
therefore gives a → z. Removing b preserves the existence of predecessors
at the other vertices. -/
theorem source_of_direct {V : List Nat} {es : History} {S : Nat → Prop}
    (hi : inside V es) (hf : fresh es) (hd : DirectOn es S) (hn : ∃ i, S i) :
    ∃ y, S y ∧ ∀ x, S x → (x,y) ∉ es := by
  induction es generalizing S with
  | nil =>
    obtain ⟨y,hy⟩ := hn
    exact ⟨y,hy,by simp⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have neq : a ≠ b := (hi _ List.mem_cons_self).2.2
    have ht : inside V es := fun e h => hi e (List.mem_cons_of_mem _ h)
    have ft : fresh es := (List.pairwise_cons.mp hf).2
    by_cases h : S a ∧ S b
    · let T := fun i => S i ∧ i ≠ b
      have dt : DirectOn es T := by
        intro x y hx hy n p
        exact (List.mem_cons.mp (hd x y hx.1 hy.1 n (.inl p))).resolve_left
          (fun e => hy.2 (congrArg Prod.snd e))
      obtain ⟨y,hy,src⟩ := ih ht ft dt ⟨a,h.1,neq⟩
      refine ⟨y,hy.1,?_⟩
      intro x hx he
      have old := (List.mem_cons.mp he).resolve_left (fun e => hy.2 (congrArg Prod.snd e))
      by_cases eq : x = b
      · subst x
        have ay : a ≠ y := by
          intro e
          subst y
          exact fresh_asymm hf neq List.mem_cons_self he
        have p : path a y ((a,b)::es) := .inr ⟨rfl,pathOfEdge old⟩
        exact src a ⟨h.1,neq⟩ ((List.mem_cons.mp (hd a y h.1 hy.1 ay p)).resolve_left
          (fun e => hy.2 (congrArg Prod.snd e)))
      · exact src x ⟨hx,eq⟩ old
    · have outside (x y : Nat) (hx : S x) (hy : S y) : (x,y) ≠ (a,b) := by
        intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact h ⟨hx,hy⟩
      have dt : DirectOn es S := fun x y hx hy n p =>
        (List.mem_cons.mp (hd x y hx hy n (.inl p))).resolve_left (outside x y hx hy)
      obtain ⟨y,hy,src⟩ := ih ht ft dt hn
      exact ⟨y,hy,fun x hx he =>
        src x hx ((List.mem_cons.mp he).resolve_left (outside x y hx hy))⟩

end RA
