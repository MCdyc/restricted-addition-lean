import RestrictedAddition.PairDefs

namespace RA.Pair

def Y (P U : Pred) : Pred := fun x => P x ∨ U x
def Z (P Q U : Pred) : Pred := fun x => Q x ∨ (P x ∧ U x)

open Classical in
private noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

private theorem num_step (x : Nat) (L : List Nat) (P : Pred) :
    num (x::L) P = bit (P x) + num L P := by
  classical
  by_cases h : P x <;> simp [num,bit,h,Nat.add_comm]

/-- Each minimum gives two choices. The four inequalities count the same
parents using either the set itself or the corresponding row budget. -/
private theorem slots {A B F G S T X W : Prop}
    (h₁ : A → G ∧ (T ∨ S ∧ F)) (h₂ : B → S ∧ F)
    (h₃ : A → B → T) (hx : X → ¬ S ∧ F)
    (hw : W → ¬ T ∧ (G ∨ S ∧ F ∧ ¬ B)) :
    bit A + bit B ≤ bit S + bit T ∧
    bit A + bit B + bit X ≤ bit F + bit T ∧
    bit A + bit B + bit W ≤ bit S + bit G ∧
    bit A + bit B + bit X + bit W ≤ bit F + bit G := by
  unfold bit
  grind

private theorem ext_y {es : History} {L : List Nat} {a b x : Nat} {P Q U E D : Pred}
    (c : Cut es L a b P Q U E D) (hx : x ∈ L) (h : Ext L es (Y P U) x) :
    ¬ Y P U x ∧ Knows es b x := by
  obtain ⟨hn,y,hy,hp,he⟩ := h
  refine ⟨hn,?_⟩
  rcases hp with hp | hu
  · exact (c.extP x hx ⟨fun e => hn (.inl e),y,hy,hp,he⟩).2.resolve_left
      (fun e => hn (.inr e))
  · exact c.extU x hx ⟨fun e => hn (.inr e),y,hy,hu,he⟩

private theorem ext_z {es : History} {L : List Nat} {a b x : Nat} {P Q U E D : Pred}
    (c : Cut es L a b P Q U E D) (hx : x ∈ L) (h : Ext L es (Z P Q U) x) :
    ¬ Z P Q U x ∧ (Knows es a x ∨ Y P U x ∧ Knows es b x ∧ ¬ Parents es b x) := by
  obtain ⟨hn,y,hy,hp,he⟩ := h
  refine ⟨hn,?_⟩
  rcases hp with hq | ⟨hp,hu⟩
  · exact .inl (c.extQ x hx ⟨fun e => hn (.inl e),y,hy,hq,he⟩)
  · by_cases px : P x
    · have nx : ¬ U x := fun h => hn (.inr ⟨px,h⟩)
      exact .inr ⟨.inl px,c.extU x hx ⟨nx,y,hy,hu,he⟩,fun h => nx (c.hu x hx h)⟩
    · exact .inl (c.extP x hx ⟨px,y,hy,hp,he⟩).1

theorem pair_count_slots {es : History} {L : List Nat} {a b : Nat} {P Q U E D : Pred}
    (c : Cut es L a b P Q U E D) {V : List Nat} (sub : V ⊆ L) :
    num V (Parents es a) + num V (Parents es b) ≤
      num V (Y P U) + num V (Z P Q U) ∧
    num V (Parents es a) + num V (Parents es b) + num V (Ext L es (Y P U)) ≤
      num V (Knows es b) + num V (Z P Q U) ∧
    num V (Parents es a) + num V (Parents es b) + num V (Ext L es (Z P Q U)) ≤
      num V (Y P U) + num V (Knows es a) ∧
    num V (Parents es a) + num V (Parents es b) + num V (Ext L es (Y P U)) +
      num V (Ext L es (Z P Q U)) ≤ num V (Knows es b) + num V (Knows es a) := by
  induction V with
  | nil => simp [num]
  | cons x V ih =>
    obtain ⟨hx,hv⟩ := List.cons_subset.mp sub
    have rest := ih hv
    have ha (h : Parents es a x) :
        Knows es a x ∧ (Z P Q U x ∨ Y P U x ∧ Knows es b x) := by
      refine ⟨pathOfEdge h,?_⟩
      rcases (c.partition x hx).1.mp h with he | hd
      · obtain ⟨hp,hu | hf⟩ := c.ep x hx he
        · exact .inl (.inr ⟨hp,hu⟩)
        · exact .inr ⟨.inl hp,hf⟩
      · exact .inl (.inl (c.dq x hx hd))
    have hb (h : Parents es b x) : Y P U x ∧ Knows es b x :=
      ⟨.inr (c.hu x hx h),pathOfEdge h⟩
    have hab (h : Parents es a x) (h' : Parents es b x) : Z P Q U x := by
      rcases (c.partition x hx).1.mp h with he | hd
      · exact .inr ⟨(c.ep x hx he).1,c.hu x hx h'⟩
      · exact .inl (c.dq x hx hd)
    have here := slots ha hb hab (ext_y c hx) (ext_z c hx)
    simp only [num_step]
    omega

theorem pair_union {es : History} {L : List Nat} {a b t : Nat} {P Q U E D : Pred}
    (c : Cut es L a b P Q U E D) (k : Nat)
    (ha : num L (Knows es a) + k ≤ t)
    (hb : num L (Knows es b) + edge es a b ≤ t) :
    num L (Parents es a) + num L (Parents es b) + edge es a b ≤
      min (num L (Y P U)) (t - 1 - num L (Ext L es (Y P U))) +
      min (num L (Z P Q U)) (t - k - num L (Ext L es (Z P Q U))) + 1 := by
  have h := pair_count_slots c (List.Subset.refl L)
  have he : edge es a b ≤ 1 := by unfold edge; split <;> omega
  omega

end RA.Pair
