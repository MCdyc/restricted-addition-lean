import RestrictedAddition.TriVia

namespace RA.Tri

/-- A witness in the tail is still a witness after prepending an edge
    that cannot be the missing shortcut. -/
private theorem via_cons {es : History} {e : Edge} {x y z : Nat}
    (hne : (x,z) ≠ e) (h : Via es x y z) : Via (e::es) x y z := by
  obtain ⟨missing,l,s,eq,he⟩ := h
  exact ⟨fun h' => missing ((List.mem_cons.mp h').resolve_left hne),
    e::l,s,by rw [eq,List.cons_append],he⟩

/-- At the first internal edge a → b, every transfer b → y goes later.
    Its shortcut a → y lets us remove b while searching for a source. -/
private theorem via_source {V : List Nat} {es : History} {S : Nat → Prop}
    (hi : inside V es) (hf : fresh es) (hn : ∃ i, S i)
    (no : ∀ a, S a → ∀ b, S b → ∀ c, S c → ¬ Via es a b c) :
    ∃ y, S y ∧ ∀ x, S x → (x,y) ∉ es := by
  induction es generalizing S with
  | nil =>
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,hi,by simp⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have ab : a ≠ b := (hi _ List.mem_cons_self).2.2
    have ht : inside V es := fun f he => hi f (List.mem_cons_of_mem _ he)
    have ft : fresh es := (List.pairwise_cons.mp hf).2
    by_cases h : S a ∧ S b
    · let T := fun i => S i ∧ i ≠ b
      have outside {x y : Nat} (hy : T y) : (x,y) ≠ (a,b) :=
        fun eq => hy.2 (congrArg Prod.snd eq)
      have nt : ∀ x, T x → ∀ y, T y → ∀ z, T z → ¬ Via es x y z :=
        fun x hx y hy z hz via =>
          no x hx.1 y hy.1 z hz.1 (via_cons (outside hz) via)
      obtain ⟨y,hy,src⟩ := ih ht ft ⟨a,h.1,ab⟩ nt
      refine ⟨y,hy.1,?_⟩
      intro x hx he
      have old := (List.mem_cons.mp he).resolve_left (outside hy)
      by_cases eq : x = b
      · subst x
        have missing : (a,y) ∉ (a,b)::es :=
          fun e => src a ⟨h.1,ab⟩ ((List.mem_cons.mp e).resolve_left (outside hy))
        exact no a h.1 b h.2 y hy.1 ⟨missing,[],es,rfl,old⟩
      · exact src x ⟨hx,eq⟩ old
    · have outside {x y : Nat} (hx : S x) (hy : S y) : (x,y) ≠ (a,b) := by
        intro eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact h ⟨hx,hy⟩
      obtain ⟨y,hy,src⟩ := ih ht ft hn (fun x hx y hy z hz via =>
        no x hx y hy z hz (via_cons (outside hx hz) via))
      exact ⟨y,hy,fun x hx e => src x hx ((List.mem_cons.mp e).resolve_left (outside hx hy))⟩

/-- The absence of an unshortened chronological two-edge path on R
    yields a topological order of all transfers internal to R. -/
theorem via_order {R V : List Nat} {es : History}
    (hi : inside V es) (hf : fresh es) (nd : R.Nodup)
    (no : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ¬ Via es a b c) :
    ∃ T : List Nat, T.Perm R ∧ T.Pairwise (fun x y => (y,x) ∉ es) := by
  by_cases h : R = []
  · subst R
    exact ⟨[],List.Perm.refl _,List.Pairwise.nil⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨y,hy,src⟩ := via_source (S := fun i => i ∈ R) hi hf ⟨a,ha⟩ no
  have lt : (R.erase y).length < R.length := by
    rw [List.length_erase_of_mem hy]
    have := List.length_pos_of_mem hy
    omega
  have rest : ∀ a ∈ R.erase y, ∀ b ∈ R.erase y, ∀ c ∈ R.erase y, ¬ Via es a b c :=
    fun a ha b hb c hc => no a (List.mem_of_mem_erase ha) b
      (List.mem_of_mem_erase hb) c (List.mem_of_mem_erase hc)
  obtain ⟨T,hp,ho⟩ := via_order hi hf (nd.erase y) rest
  refine ⟨y::T,(hp.cons y).trans (List.perm_cons_erase hy).symm,
    List.pairwise_cons.mpr ⟨?_,ho⟩⟩
  exact fun x hx => src x (List.mem_of_mem_erase (hp.mem_iff.mp hx))
termination_by R.length
decreasing_by exact lt

end RA.Tri

