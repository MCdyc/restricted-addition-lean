import RestrictedAddition.EarlyNum

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t u v : Nat}

/-- At the earliest common high point, no ordinary parent is common high. -/
private theorem noCommonParent {f g x : Nat} (k : Basic es L a b c t)
    (hx : x ∈ L)
    (mn : ∀ i ∈ L, H es L t f i ∧ H es L t g i → rank L x ≤ rank L i)
    (i : Nat) (hi : i ∈ L) (e : Parents es x i) :
    ¬(H es L t f i ∧ H es L t g i) :=
  fun both => Nat.not_le_of_lt (k.order i hi x hx e) (mn i hi both)

/-- When the rich row starts first, every parent is charged to the other row. -/
private theorem toOther {f g x q r : Nat} (k : Basic es L a b c t)
    (hf : f ∈ [a,b,c]) (hg : g ∈ [a,b,c])
    (ff : First es L t f q) (rg : Rich es L t g r)
    (ord : rank L r ≤ rank L q)
    (hx : x ∈ L) (fx : H es L t f x) (gx : H es L t g x)
    (mn : ∀ i ∈ L, H es L t f i ∧ H es L t g i → rank L x ≤ rank L i) :
    ∀ i ∈ L, Parents es x i → J es L t f i := by
  intro i hi e
  rcases k.fromJ f hf x hx fx.1 i hi e with fi | ji
  · have gi := (k.fromJ g hg x hx gx.1 i hi e).resolve_left
      (fun h => noCommonParent k hx mn i hi e ⟨fi,h⟩)
    exact (Nat.not_le_of_lt (rg.earlier i hi gi)
      (Nat.le_trans ord (ff.min i hi fi))).elim
  · exact ji

/-- The first A-high point has at least t-2 earlier parents in J_A. -/
private theorem spareA {q : Nat} (s : Score es L a b c t)
    (k : Basic es L a b c t) (fa : First es L t a q) :
    num L (fun i => J es L t a i ∧ rank L q ≤ rank L i) ≤ 1 := by
  have count := nsplit L (J es L t a) (fun i => rank L q ≤ rank L i)
  have sub : ∀ i ∈ L, Parents es q i → J es L t a i ∧ ¬ rank L q ≤ rank L i := by
    intro i hi e
    have lt := k.order i hi q fa.mem e
    have nj : ¬H es L t a i := fun h => Nat.not_le_of_lt lt (fa.min i hi h)
    exact ⟨(k.fromJ a (by simp) q fa.mem fa.high.1 i hi e).resolve_left nj,
      Nat.not_le_of_lt lt⟩
  have bound := nle (P := Parents es q)
    (Q := fun i => J es L t a i ∧ ¬ rank L q ≤ rank L i) sub
  have low := k.high2 q fa.mem fa.high.2 a (by simp)
    (k.avoid a (by simp) q fa.mem fa.high.1)
  have eq := k.cnt q fa.mem
  have cap := s.ja
  omega

/-- In the opposite order, the only parents outside the rich row's J
    are high in that row and use a late position in J_A. -/
private theorem toLate {g x q r : Nat} (k : Basic es L a b c t)
    (rg : Rich es L t g r)
    (ord : rank L q ≤ rank L r)
    (hx : x ∈ L) (ax : H es L t a x)
    (mn : ∀ i ∈ L, H es L t a i ∧ H es L t g i → rank L x ≤ rank L i) :
    ∀ i ∈ L, Parents es x i ∧ H es L t g i →
      J es L t a i ∧ rank L q ≤ rank L i := by
  rintro i hi ⟨e,gi⟩
  have na : ¬H es L t a i :=
    fun ai => noCommonParent k hx mn i hi e ⟨ai,gi⟩
  exact ⟨(k.fromJ a (by simp) x hx ax.1 i hi e).resolve_left na,
    Nat.le_trans ord (rg.min i hi gi)⟩

private theorem countWithHigh {g x : Nat} (k : Basic es L a b c t)
    (hg : g ∈ [a,b,c]) (hx : x ∈ L) (gx : H es L t g x) :
    ordinary es L x ≤ num L (J es L t g) +
      num L (fun i => Parents es x i ∧ H es L t g i) := by
  rw [k.cnt x hx]
  refine Nat.le_trans ?_ (nunion L (J es L t g)
    (fun i => Parents es x i ∧ H es L t g i))
  apply nle
  intro i hi e
  rcases k.fromJ g hg x hx gx.1 i hi e with h | j
  · exact .inr ⟨e,h⟩
  · exact .inl j

theorem disBC (d : Data es L a b c t ab bc ca) (_s : Score es L a b c t)
    (k : Basic es L a b c t) (rb : Rich es L t b u) (rc : Rich es L t c v) :
    ∀ i ∈ L, H es L t b i → ¬H es L t c i := by
  intro i hi hbi hci
  obtain ⟨x,hx,⟨bx,cx⟩,mn⟩ := earliest
    (P := fun j => H es L t b j ∧ H es L t c j) hi ⟨hbi,hci⟩
  have nd := (List.nodup_append.mp d.r.setup.nd).1
  have ne : b ≠ c := by simp at nd; exact nd.2
  have low := k.high1 x hx bx.2 b (by simp) c (by simp) ne
    (k.avoid b (by simp) x hx bx.1) (k.avoid c (by simp) x hx cx.1)
  have large := d.r.large
  rw [k.cnt x hx] at low
  rcases Nat.le_total (rank L u) (rank L v) with ord | ord
  · have sub := toOther k (by simp) (by simp) rc.toFirst rb ord hx cx bx
      (fun j hj h => mn j hj ⟨h.2,h.1⟩)
    have cap := Nat.le_trans (nle sub) rc.small
    omega
  · have sub := toOther k (by simp) (by simp) rb.toFirst rc ord hx bx cx mn
    have cap := Nat.le_trans (nle sub) rb.small
    omega

theorem disAC (d : Data es L a b c t ab bc ca) (s : Score es L a b c t)
    (k : Basic es L a b c t) (_rb : Rich es L t b u) (rc : Rich es L t c v)
    (la : NoSend L es b (Late es L a ab))
    (before : ∀ i ∈ L, (i,a) ∈ ab → rank L i < rank L v) :
    ∀ i ∈ L, H es L t a i → ¬H es L t c i := by
  intro i hi hai hci
  obtain ⟨x,hx,⟨ax,cx⟩,mn⟩ := earliest
    (P := fun j => H es L t a j ∧ H es L t c j) hi ⟨hai,hci⟩
  have late : Late es L a ab x := by
    obtain ⟨l,r,p,e,hp,_,back⟩ := ax.1
    have root : Root es L a p x := ⟨l,r,p,e,hp,rfl,back⟩
    have vx := rc.min x hx cx
    have xp := k.back a (by simp) p hp x hx root
    exact ⟨l,r,p,e,hp,fun h => Nat.not_le_of_lt (before p hp h) (Nat.le_trans vx xp),back⟩
  have low := k.high0 x hx ax.2 (k.avoid a (by simp) x hx ax.1)
    (la x hx late) (k.avoid c (by simp) x hx cx.1)
  have large := d.r.large
  obtain ⟨q,hq,aq,mq⟩ := earliest (P := H es L t a) hx ax
  have fa : First es L t a q := ⟨hq,aq,mq⟩
  rcases Nat.le_total (rank L v) (rank L q) with ord | ord
  · have sub := toOther k (by simp) (by simp) fa rc ord hx ax cx mn
    have cap := Nat.le_trans (nle sub) s.ja
    rw [k.cnt x hx] at low
    omega
  · have sub := toLate k rc ord hx ax mn
    have cap := Nat.le_trans (nle sub) (spareA s k fa)
    have count := countWithHigh k (by simp) hx cx
    have small := rc.small
    omega

theorem disAB (d : Data es L a b c t ab bc ca) (s : Score es L a b c t)
    (k : Basic es L a b c t) (rb : Rich es L t b u) (_rc : Rich es L t c v)
    {z : Nat} (hz : z ∈ L) (za : D es a z) (zv : rank L v ≤ rank L z)
    (uv : rank L u < rank L v) (zb : ¬ H es L t b z) :
    ∀ i ∈ L, H es L t a i → ¬H es L t b i := by
  intro i hi hai hbi
  obtain ⟨x,hx,⟨ax,bx⟩,mn⟩ := earliest
    (P := fun j => H es L t a j ∧ H es L t b j) hi ⟨hai,hbi⟩
  have nd := (List.nodup_append.mp d.r.setup.nd).1
  have ne : a ≠ b := by simp at nd; exact nd.1.1
  have low := k.high1 x hx ax.2 a (by simp) b (by simp) ne
    (k.avoid a (by simp) x hx ax.1) (k.avoid b (by simp) x hx bx.1)
  have large := d.r.large
  have jz : J es L t a z := .inr za
  obtain ⟨q,hq,aq,mq⟩ := earliest (P := H es L t a) hx ax
  have fa : First es L t a q := ⟨hq,aq,mq⟩
  rcases Nat.le_total (rank L u) (rank L q) with ord | ord
  · have sub := toOther k (by simp) (by simp) fa rb ord hx ax bx mn
    have notp : ¬Parents es x z := by
      intro e
      have l := rb.earlier z hz ((k.fromJ b (by simp) x hx bx.1 z hz e).resolve_left zb)
      omega
    have cap := Nat.lt_of_lt_of_le (nlt sub hz jz notp) s.ja
    rw [k.cnt x hx] at low
    omega
  · have sub := toLate k rb ord hx ax mn
    have jlate : J es L t a z ∧ rank L q ≤ rank L z := ⟨jz,by omega⟩
    have notp : ¬(Parents es x z ∧ H es L t b z) := fun h => zb h.2
    have cap := Nat.lt_of_lt_of_le (nlt sub hz jlate notp) (spareA s k fa)
    have count := countWithHigh k (by simp) hx bx
    have small := rb.small
    omega

end RA.Early
