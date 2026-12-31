import RestrictedAddition.GateOrder
import RestrictedAddition.WheelBuild
import RestrictedAddition.WheelCount

namespace RA.Gate
open Pair Grouped
variable {es : History} {L R V : List Nat} {n m t a b c : Nat}

theorem clear_bound (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (cl : Clear es [a,b,c]) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
  obtain ⟨x,y,z,p,cases⟩ := choose w cl
  have wt := setup_perm w p
  have clr := clear_perm p cl
  rw [← ((p.append_right L).map (deg es)).sum_nat]
  rcases cases with ⟨ab,ac,bc⟩ | ⟨pivot,ca⟩
  · exact clear_order wt sm clr ab ac bc
  obtain ⟨_,_,_,_,_,_,h⟩ := Wheel.build wt pivot clr ca
  obtain ⟨_,e⟩ := pivot.ab
  obtain ⟨_,g⟩ := pivot.bc
  obtain ⟨_,f,_⟩ := pivot.ca
  exact finish wt sm (Wheel.wheel_bound wt h e.rev ca g.rev f.rev)

def Sorted (es : History) (L R : List Nat) : Prop :=
  ∃ a b c, [a,b,c].Perm R ∧ Arrow es L a b ∧ Arrow es L a c ∧ Arrow es L b c

def Double (es : History) (R : List Nat) : Prop :=
  ∃ a b c, [a,b,c].Perm R ∧ hidden es c a ∧ hidden es c b

def Covered (es : History) (L R : List Nat) : Prop :=
  Clear es R ∨ Sorted es L R ∨ Double es R

theorem covered_bound (w : Setup es L R t) (sm : 3 ≤ t+1)
    (three : R.length = 3) (h : Covered es L R) :
    ((R++L).map (deg es)).sum ≤ unitBound (R.length+L.length) (t+1) := by
  rw [three]
  rcases h with cl | ⟨a,b,c,p,ab,ac,bc⟩ | ⟨a,b,c,p,ca,cb⟩
  · match R with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at three
    | [a,b,c] => exact clear_bound w sm cl
  · rw [← ((p.append_right L).map (deg es)).sum_nat]
    exact order_bound (setup_perm w p) sm ab ac bc
  · rw [← ((p.append_right L).map (deg es)).sum_nat]
    exact sink (setup_perm w p) sm ca.2 cb.2 ca.1 cb.1

end RA.Gate
