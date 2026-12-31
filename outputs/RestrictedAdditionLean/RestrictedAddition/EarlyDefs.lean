import RestrictedAddition.RemainingChain

namespace RA.Early
open Gate Pair Grouped

abbrev Low (es : History) (L : List Nat) (t i : Nat) := ordinary es L i + 3 ≤ t
abbrev High (es : History) (L : List Nat) (t i : Nat) := t < ordinary es L i + 3
abbrev M (es : History) (L : List Nat) (t v i : Nat) := Low es L t i ∧ (v,i) ∉ es
abbrev D (es : History) (v i : Nat) := path i v es ∧ (i,v) ∉ es
abbrev J (es : History) (L : List Nat) (t v i : Nat) := M es L t v i ∨ D es v i
abbrev H (es : History) (L : List Nat) (t v i : Nat) := Zone es L v i ∧ High es L t i
abbrev rank (L : List Nat) (x : Nat) := L.idxOf x

/-- The last timing case after the five-region estimate. -/
structure Data (es : History) (L : List Nat) (a b c t : Nat) (ab bc ca : History) : Prop where
  r : Residue es L a b c t ab bc ca
  miss : (a,b) ∉ es
  lt : ab.length < bc.length

structure Score (es : History) (L : List Nat) (a b c t : Nat) : Prop where
  full : ∀ i ∈ L, High es L t i → ordinary es L i + sends es [a,b,c] i = t
  ja : num L (J es L t a) ≤ t-1
  jb : num L (M es L t b) + num L (D es b) ≤ t-2
  jc : num L (M es L t c) + num L (D es c) ≤ t-2
  pb : num L (Parents es b) = num L (M es L t b) + 1
  pc : num L (M es L t c) < num L (Parents es c)

structure First (es : History) (L : List Nat) (t v q : Nat) : Prop where
  mem : q ∈ L
  high : H es L t v q
  min : ∀ i ∈ L, H es L t v i → rank L q ≤ rank L i

/-- For the first high vertex in either tight zone, all indirect
ordinary labels are earlier direct parents of that same vertex. -/
structure Rich (es : History) (L : List Nat) (t v q : Nat) : Prop extends First es L t v q where
  small : num L (J es L t v) ≤ t-2
  tight : t-2 = num L (M es L t v) + num L (D es v)
  earlier : ∀ i ∈ L, J es L t v i → rank L i < rank L q
  pred : ∀ i ∈ L, D es v i → (i,q) ∈ es
  out : ∀ i ∈ L, D es v i → ¬Zone es L v i
  two : ordinary es L q = t-2

structure Basic (es : History) (L : List Nat) (a b c t : Nat) : Prop where
  high2 : ∀ i ∈ L, High es L t i → ∀ v ∈ [a,b,c], (v,i) ∉ es → t-2 ≤ ordinary es L i
  high1 : ∀ i ∈ L, High es L t i → ∀ v ∈ [a,b,c], ∀ w ∈ [a,b,c], v ≠ w →
    (v,i) ∉ es → (w,i) ∉ es → t-1 ≤ ordinary es L i
  high0 : ∀ i ∈ L, High es L t i → (a,i) ∉ es → (b,i) ∉ es → (c,i) ∉ es → t ≤ ordinary es L i
  avoid : ∀ v ∈ [a,b,c], NoSend L es v (Zone es L v)
  fromJ : ∀ v ∈ [a,b,c], ∀ x ∈ L, Zone es L v x →
    ∀ i ∈ L, (i,x) ∈ es → H es L t v i ∨ J es L t v i
  order : ∀ i ∈ L, ∀ j ∈ L, (i,j) ∈ es → rank L i < rank L j
  back : ∀ v ∈ [a,b,c], ∀ p ∈ L, ∀ i ∈ L, Root es L v p i → rank L i ≤ rank L p
  cnt : ∀ i ∈ L, ordinary es L i = num L (Parents es i)

structure Times (es : History) (L : List Nat) (a b c t : Nat) (ab bc ca : History) : Prop where
  la : NoSend L es b (Late es L a ab)
  lb : NoSend L es a (Late es L b ab)
  lc : NoSend L es a (Late es L c ca)
  passB : ∀ i ∈ L, (i,b) ∈ ab → Zone es L c i ∨ D es c i
  passC : ∀ i ∈ L, (i,c) ∈ ca → Zone es L a i ∨ D es a i
  passA : ∀ i ∈ L, (i,a) ∈ ab → Zone es L b i ∨ D es b i
  before : ∀ i ∈ L, (i,a) ∈ ab → ∃ j ∈ L, (j,b) ∈ ab ∧ rank L i ≤ rank L j
  wtB : ∀ q, Rich es L t b q → ∃ j ∈ L, (j,b) ∈ ab ∧ H es L t b j ∧
    (∀ i ∈ L, D es b i → Zone es L c i ∨ D es c i)
  wtC : ∀ q, Rich es L t c q → ∃ j ∈ L, (j,c) ∈ ca ∧ H es L t c j ∧
    (∀ i ∈ L, D es c i → Zone es L a i ∨ D es a i)
  lateB : ∀ x ∈ L, Late es L b ab x → ∀ i ∈ L, (i,x) ∈ es →
    Late es L b ab i ∨ D es b i ∨ (i,b) ∈ ab
  lateC : ∀ x ∈ L, Late es L c ca x → ∀ i ∈ L, (i,x) ∈ es →
    Late es L c ca i ∨ D es c i ∨ (i,c) ∈ ca

end RA.Early
