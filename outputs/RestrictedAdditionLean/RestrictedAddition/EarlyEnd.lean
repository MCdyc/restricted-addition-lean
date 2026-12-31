import RestrictedAddition.EarlyNum

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t u v : Nat}

/-- If the early parents and all low members of the late region are
covered by Q, and even with the indirect labels Q is too small to feed
a high point of the late region, then Q covers every parent. -/
private theorem cover_late {l : History} {w : Nat} {Q : Pred}
    (k : Basic es L a b c t) (large : 3 ≤ t) (hw : w ∈ [a,b,c]) (ne : a ≠ w)
    (avoid : NoSend L es a (Late es L w l))
    (boundary : ∀ x ∈ L, Late es L w l x → ∀ i ∈ L, (i,x) ∈ es →
      Late es L w l i ∨ D es w i ∨ (i,w) ∈ l)
    (pre : ∀ i ∈ L, (i,w) ∈ l → Q i)
    (low : ∀ i ∈ L, Late es L w l i → Low es L t i → Q i)
    (size : num L (fun i => D es w i ∨ Q i) ≤ t-2) :
    ∀ i ∈ L, Parents es w i → Q i := by
  intro i hi edge
  by_cases e : (i,w) ∈ l
  · exact pre i hi e
  have late : Late es L w l i := area_parents hi e edge
  by_cases lo : Low es L t i
  · exact low i hi late lo
  obtain ⟨x,hx,⟨xl,xh⟩,first⟩ :=
    earliest (P:=fun j => Late es L w l j ∧ High es L t j) hi ⟨late,Nat.lt_of_not_ge lo⟩
  have lower := k.high1 x hx xh a (by simp) w hw ne (avoid x hx xl)
    (k.avoid w hw x hx (area_mono (fun _ _ => trivial) xl))
  rw [k.cnt x hx] at lower
  have upper : num L (Parents es x) ≤ t-2 := by
    refine Nat.le_trans (nle ?_) size
    intro j hj jx
    rcases boundary x hx xl j hj jx with jl | jd | jp
    · refine .inr (low j hj jl (Nat.le_of_not_gt ?_))
      intro high
      exact Nat.not_lt_of_ge (first j hj ⟨jl,high⟩) (k.order j hj x hx jx)
    · exact .inl jd
    · exact .inr (pre j hj jp)
  omega

/-- The early high parents of C use strictly more places in J_A than
the marks of C lying outside J_A can supply. Removing these parents
leaves too few places to cover all ordinary labels of B. -/
theorem final_count (d : Data es L a b c t ab bc ca)
    (s : Score es L a b c t) (k : Basic es L a b c t)
    (m : Times es L a b c t ab bc ca) (rb : Rich es L t b u) (rc : Rich es L t c v)
    (uv : rank L u < rank L v)
    (db : ∀ i ∈ L, D es b i → Zone es L c i ∨ D es c i)
    (dc : ∀ i ∈ L, D es c i → J es L t a i)
    (bc0 : ∀ i ∈ L, H es L t b i → ¬H es L t c i)
    (ac0 : ∀ i ∈ L, H es L t a i → ¬H es L t c i) : False := by
  have large := d.r.large
  have nd := (List.nodup_append.mp d.r.setup.nd).1
  simp at nd
  have caSub : ca ⊆ es := by
    obtain ⟨_,_,e,_⟩ := d.r.tca
    rw [e]
    exact List.subset_append_left _ _
  have abSub : ab ⊆ es := by
    obtain ⟨_,_,e,_⟩ := d.r.tab
    rw [e]
    exact List.subset_append_left _ _
  let G : Pred := fun i => (i,c) ∈ ca ∧ High es L t i
  let O : Pred := fun i => M es L t c i ∧ ¬J es L t a i
  let Z : Pred := fun i => M es L t c i ∧ J es L t a i
  have gh : ∀ i ∈ L, G i → H es L t c i :=
    fun _ hi g => ⟨area_parents hi trivial (caSub g.1),g.2⟩
  have gj : ∀ i ∈ L, G i → J es L t a i := by
    intro i hi g
    refine .inr ((m.passC i hi g.1).resolve_left ?_)
    exact fun za => ac0 i hi ⟨za,g.2⟩ (gh i hi g)
  have splitC : num L (M es L t c) = num L Z + num L O :=
    nsplit L (M es L t c) (J es L t a)
  have more : num L O < num L G := by
    apply Nat.lt_of_not_ge
    intro tooFew
    let Q : Pred := fun i => G i ∨ Z i
    have sizeQ : num L Q ≤ num L (M es L t c) := by
      have add : num L Q ≤ num L G + num L Z := nunion L G Z
      omega
    have size : num L (fun i => D es c i ∨ Q i) ≤ t-2 := by
      have add := nunion L (D es c) Q
      have sum := s.jc
      omega
    have pre : ∀ i ∈ L, (i,c) ∈ ca → Q i := by
      intro i hi e
      by_cases low : Low es L t i
      · have zc : Zone es L c i := area_parents hi trivial (caSub e)
        refine .inr ⟨⟨low,k.avoid c (by simp) i hi zc⟩,?_⟩
        rcases m.passC i hi e with za | da
        · exact .inl ⟨low,k.avoid a (by simp) i hi za⟩
        · exact .inr da
      · exact .inl ⟨e,Nat.lt_of_not_ge low⟩
    have low : ∀ i ∈ L, Late es L c ca i → Low es L t i → Q i := by
      intro i hi late lo
      have zc : Zone es L c i := area_mono (fun _ _ => trivial) late
      exact .inr ⟨⟨lo,k.avoid c (by simp) i hi zc⟩,.inl ⟨lo,m.lc i hi late⟩⟩
    have sub := cover_late k large (by simp : c ∈ [a,b,c]) nd.1.2 m.lc m.lateC pre low size
    exact Nat.not_le_of_lt s.pc (Nat.le_trans (nle sub) sizeQ)
  let R : Pred := fun i => J es L t a i ∧ ¬G i
  let N : Pred := fun i => R i ∨ O i
  have sizeN : num L N ≤ t-2 := by
    have inside : num L G ≤ num L (fun i => J es L t a i ∧ G i) :=
      nle fun i hi g => ⟨gj i hi g,g⟩
    have splitA : num L (J es L t a) = num L (fun i => J es L t a i ∧ G i) + num L R :=
      nsplit L (J es L t a) G
    have add : num L N ≤ num L R + num L O := nunion L R O
    have bound := s.ja
    omega
  have intoN (i : Nat) (hi : i ∈ L) (passed : Zone es L c i ∨ D es c i)
      (no : ¬H es L t c i) : N i := by
    have ng : ¬G i := fun g => no (gh i hi g)
    by_cases ja : J es L t a i
    · exact .inl ⟨ja,ng⟩
    have zc := passed.resolve_right fun di => ja (dc i hi di)
    have lo : Low es L t i := Nat.le_of_not_gt fun h => no ⟨zc,h⟩
    exact .inr ⟨⟨lo,k.avoid c (by simp) i hi zc⟩,ja⟩
  have indirect : ∀ i ∈ L, D es b i → N i := by
    intro i hi di
    refine intoN i hi (db i hi di) ?_
    intro h
    exact Nat.not_lt_of_ge (rc.min i hi h) (Nat.lt_trans (rb.earlier i hi (.inr di)) uv)
  have preB : ∀ i ∈ L, (i,b) ∈ ab → N i := by
    intro i hi e
    refine intoN i hi (m.passB i hi e) ?_
    intro h
    exact bc0 i hi ⟨area_parents hi trivial (abSub e),h.2⟩ h
  have lowB : ∀ i ∈ L, Late es L b ab i → Low es L t i → N i := by
    intro i hi late lo
    exact .inl ⟨.inl ⟨lo,m.lb i hi late⟩,fun g => Nat.not_lt_of_ge lo g.2⟩
  have sizeB : num L (fun i => D es b i ∨ N i) ≤ t-2 := by
    refine Nat.le_trans (nle ?_) sizeN
    exact fun i hi h => h.elim (indirect i hi) id
  have direct := cover_late k large (by simp : b ∈ [a,b,c]) nd.1.1 m.lb m.lateB preB lowB sizeB
  have directN : num L (Parents es b) ≤ num L (fun i => N i ∧ Parents es b i) :=
    nle fun i hi e => ⟨direct i hi e,e⟩
  have indirectN : num L (D es b) ≤ num L (fun i => N i ∧ ¬Parents es b i) :=
    nle fun i hi di => ⟨indirect i hi di,di.2⟩
  have splitB := nsplit L N (Parents es b)
  have tight := rb.tight
  have pb := s.pb
  omega

end RA.Early
