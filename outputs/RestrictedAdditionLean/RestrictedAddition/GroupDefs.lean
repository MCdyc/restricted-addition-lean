import RestrictedAddition.PairBound

namespace RA.Grouped

def deg (es : History) (i : Nat) := (senders i es).length

def ordinary (es : History) (L : List Nat) (i : Nat) :=
  ((senders i es).filter fun j => decide (j ∈ L)).length

def sends (es : History) (B : List Nat) (i : Nat) :=
  (B.filter (fun j => decide ((j,i) ∈ es))).length

def zone (es : History) (L B : List Nat) (i : Nat) : Prop :=
  ∃ v ∈ B, Pair.Area (Pair.induced es (B++L)) L v (fun _ => True) i

/-- h counts possible outside senders. In the zone of B, later blocks
can use at most h minus the number of preceding exceptional vertices. -/
def Fits (es : History) (L B F : List Nat) (s h : Nat) : Prop :=
  (∀ v ∈ B, s + sends es F v ≤ h) ∧
  (∀ i ∈ L, zone es L B i → s + sends es F i ≤ h)

structure Setup (es : History) (L R : List Nat) (t : Nat) : Prop where
  hi : inside (R++L) es
  hf : fresh es
  nd : (R++L).Nodup
  ho : L.Pairwise (fun x y => (y,x) ∉ es)
  hc : CleanRows es L
  cap : ∀ i ∈ R++L, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ t+1

def credit (es : History) (L B F : List Nat) (s t i : Nat) :=
  min (B.length - sends es B i) (t - (ordinary es L i + s + sends es B i + sends es F i))

/-- A partition into consecutive groups of one or two exceptional
receivers. The index s counts earlier receivers and w is the total cost. -/
inductive Plan (es : History) (L : List Nat) : Nat → List Nat → Nat → Prop where
  | nil (s : Nat) : Plan es L s [] 0
  | step {s h w : Nat} {B F : List Nat} (size : B.length = 1 ∨ B.length = 2)
      (fit : Fits es L B F s h) (rest : Plan es L (s+B.length) F w) :
      Plan es L s (B++F) (B.length*h + unitBound B.length B.length + w)

def room (es : History) (R : List Nat) (t i : Nat) :=
  min (R.length - sends es R i) (t - deg es i)

end RA.Grouped
