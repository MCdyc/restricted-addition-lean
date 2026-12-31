import RestrictedAddition.TriDefs

namespace RA.Tri
open Pair

noncomputable def bit (p : Prop) : Int := by
  classical
  exact if p then 1 else 0

private def weight (p : Bool) : Int := if p then 1 else 0

/-- The five memberships and three known labels give 256 possibilities. -/
private theorem truth_table : ∀ p q u v w a b c : Bool,
    let j := p || u || w
    let k := v || ((p || u) && w)
    let z := q || (p && (u || (v && w)))
    let p' := p || (a && b && c)
    let q' := q || a
    let u' := u || (b && c)
    let v' := v || b
    let w' := w || c
    let j' := p' || u' || w'
    let k' := v' || ((p' || u') && w')
    let z' := q' || (p' && (u' || (v' && w')))
    weight ((p && (a && b && c)) || (q && a)) +
      weight ((u && (b && c)) || (v && b)) + weight (w && c) ≤
      min (weight j) (weight c - weight (j' && !j)) +
      min (weight k) (weight b - weight (k' && !k)) +
      min (weight z) (weight a - weight (z' && !z)) := by
  decide +kernel

private theorem weight_eq (p : Bool) : weight p = bit (p = true) := by
  cases p <;> simp [weight,bit]

private theorem local_table (p q u v w a b c : Prop) :
    let j := p ∨ u ∨ w
    let k := v ∨ ((p ∨ u) ∧ w)
    let z := q ∨ (p ∧ (u ∨ (v ∧ w)))
    let p' := p ∨ (a ∧ b ∧ c)
    let q' := q ∨ a
    let u' := u ∨ (b ∧ c)
    let v' := v ∨ b
    let w' := w ∨ c
    let j' := p' ∨ u' ∨ w'
    let k' := v' ∨ ((p' ∨ u') ∧ w')
    let z' := q' ∨ (p' ∧ (u' ∨ (v' ∧ w')))
    bit ((p ∧ (a ∧ b ∧ c)) ∨ (q ∧ a)) +
      bit ((u ∧ (b ∧ c)) ∨ (v ∧ b)) + bit (w ∧ c) ≤
      min (bit j) (bit c - bit (j' ∧ ¬j)) +
      min (bit k) (bit b - bit (k' ∧ ¬k)) +
      min (bit z) (bit a - bit (z' ∧ ¬z)) := by
  classical
  simpa only [weight_eq,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,decide_eq_true_eq,or_assoc,and_assoc] using
    truth_table (decide p) (decide q) (decide u) (decide v) (decide w)
      (decide a) (decide b) (decide c)

private theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  split <;> split <;> grind

private theorem adjust {p q s t : Prop} (h : p → q) :
    min (bit s) (bit t - bit q) ≤ min (bit s) (bit t - bit p) := by
  have := bit_mono h
  omega

private theorem step {es : History} {L : List Nat} {i x : Nat} {S : Pred} {T : Prop}
    (he : Ext L es S i → T) (hx : x ∈ L) (e : (i,x) ∈ es) :
    S x → S i ∨ T := by
  intro h
  by_cases hi : S i
  · exact .inl hi
  · exact .inr (he ⟨hi,x,hx,h,e⟩)

theorem bits {es : History} {L : List Nat} {a b c : Nat} {P Q U V W : Pred}
    (h : RA.Tri.Cut es L a b c P Q U V W) (i : Nat) (hi : i ∈ L) :
    bit (Parents es a i) + bit (Parents es b i) + bit (Parents es c i) ≤
      min (bit (J P U W i)) (bit (Knows es c i) - bit (Ext L es (J P U W) i)) +
      min (bit (K P U V W i)) (bit (Knows es b i) - bit (Ext L es (K P U V W) i)) +
      min (bit (RA.Tri.Z P Q U V W i))
        (bit (Knows es a i) - bit (Ext L es (RA.Tri.Z P Q U V W) i)) := by
  have table := local_table (P i) (Q i) (U i) (V i) (W i)
    (Knows es a i) (Knows es b i) (Knows es c i)
  refine Int.le_trans (Int.add_le_add (Int.add_le_add (bit_mono (h.fst.early i hi))
    (bit_mono (h.snd.early i hi))) (bit_mono (h.cw i hi))) ?_
  refine Int.le_trans table (Int.add_le_add (Int.add_le_add (adjust ?_) (adjust ?_)) (adjust ?_))
  · rintro ⟨hn,x,hx,hj,e⟩
    exact ⟨hj.imp (step (h.fst.extP i hi) hx e)
      (Or.imp (step (h.snd.extP i hi) hx e) (step (h.extW i hi) hx e)),hn⟩
  · rintro ⟨hn,x,hx,hk,e⟩
    exact ⟨hk.imp (step (h.snd.extQ i hi) hx e)
      (And.imp (Or.imp (step (h.fst.extP i hi) hx e) (step (h.snd.extP i hi) hx e))
        (step (h.extW i hi) hx e)),hn⟩
  · rintro ⟨hn,x,hx,hz,e⟩
    exact ⟨hz.imp (step (h.fst.extQ i hi) hx e)
      (And.imp (step (h.fst.extP i hi) hx e) (Or.imp (step (h.snd.extP i hi) hx e)
        (And.imp (step (h.snd.extQ i hi) hx e) (step (h.extW i hi) hx e)))),hn⟩

end RA.Tri
