import RestrictedAddition.QuadSaturated

namespace RA
open Grouped

def Smaller (V : List Nat) : Prop :=
  ∀ (W : List Nat) (f : History) (k : Nat), W.length < V.length →
    W.Nodup → inside W f → fresh f → 0 < k →
    f.length ≤ unitBound W.length k + rowOverflow W f k

/-- Minimize the number of vertices, then maximize the violation and,
among ties, the number of operations. Finally use the first best threshold. -/
structure Peak (V : List Nat) (es : History) (h : Nat) : Prop where
  nd : V.Nodup
  hi : inside V es
  hf : fresh es
  pos : 0 < h
  bad : unitBound V.length h + rowOverflow V es h < es.length
  minimal : Smaller V
  best : ∀ (f : History) (k : Nat), inside V f → fresh f → 0 < k →
    f.length + (unitBound V.length h + rowOverflow V es h) ≤
    es.length + (unitBound V.length k + rowOverflow V f k)
  strict : ∀ (f : History) (k : Nat), inside V f → fresh f → 0 < k → es.length < f.length →
    f.length + (unitBound V.length h + rowOverflow V es h) <
    es.length + (unitBound V.length k + rowOverflow V f k)
  first : ∀ k, 0 < k → k < h →
    unitBound V.length h + rowOverflow V es h < unitBound V.length k + rowOverflow V es k

variable {V : List Nat} {es : History} {h : Nat}

theorem Peak.cost (p : Peak V es h) {f : History}
    (hi : inside V f) (hf : fresh f) (lt : es.length < f.length) :
    rowOverflow V es h + (f.length - es.length) + 1 ≤ rowOverflow V f h := by
  have := p.strict f h hi hf p.pos lt
  omega

end RA
