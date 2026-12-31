import RestrictedAddition.Covered

namespace RA.Gate
open Pair Grouped

def ForcedCycle (es : History) (L R : List Nat) : Prop :=
  ∃ a b c, [a,b,c].Perm R ∧ Arrow es L a b ∧ Arrow es L b c ∧ Arrow es L c a ∧
    ¬Arrow es L b a ∧ ¬Arrow es L c b ∧ ¬Arrow es L a c

private theorem from_arrow {es : History} {L R : List Nat} {a b c : Nat}
    (no : ¬Sorted es L R) (p : [a,b,c].Perm R) (ab : Arrow es L a b)
    (ac : Arrow es L a c ∨ Arrow es L c a) (bc : Arrow es L b c ∨ Arrow es L c b) :
    ForcedCycle es L R := by
  have acb : [a,c,b].Perm R := ((List.Perm.swap b c []).cons a).trans p
  have cab : [c,a,b].Perm R := (List.Perm.swap a c [b]).trans acb
  have bca : [b,c,a].Perm R :=
    ((List.Perm.swap a c []).cons b).trans ((List.Perm.swap a b [c]).trans p)
  have nac : ¬Arrow es L a c := by
    intro h
    rcases bc with g | g
    · exact no ⟨a,b,c,p,ab,h,g⟩
    · exact no ⟨a,c,b,acb,h,ab,g⟩
  have ca := ac.resolve_left nac
  have ncb : ¬Arrow es L c b := fun h => no ⟨c,a,b,cab,ca,h,ab⟩
  have edge := bc.resolve_right ncb
  exact ⟨a,b,c,p,ab,edge,ca,fun h => no ⟨b,c,a,bca,edge,h,ca⟩,ncb,nac⟩

theorem forced_cycle {es : History} {L R : List Nat} {t : Nat} (w : Setup es L R t)
    (three : R.length = 3) (no : ¬Sorted es L R) : ForcedCycle es L R := by
  match R with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at three
  | [a,b,c] =>
    obtain ⟨lab,lac,lbc,lcb⟩ := Tour.loose_triple (D:=[]) w (List.Perm.refl _)
    have rev {x y : Nat} (u : Loose es L x y) : Loose es L y x :=
      ⟨u.hi,u.hf,(List.Perm.swap y x L).nodup u.nd,u.ho,u.hc⟩
    have ac := arrow_total lac (rev lac)
    have bc := arrow_total lbc lcb
    rcases arrow_total lab (rev lab) with ab | ba
    · exact from_arrow no (List.Perm.refl _) ab ac bc
    · exact from_arrow no (List.Perm.swap a b [c]) ba bc ac

end RA.Gate
