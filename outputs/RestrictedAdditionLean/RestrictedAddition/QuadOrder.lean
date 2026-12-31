import RestrictedAddition.CutExamples

namespace RA.Quad
open Grouped Gate Pair

/-- All six cuts are compatible with the indicated order of the four rows. -/
structure Ordered (es : History) (L : List Nat) (a b c d : Nat) : Prop where
  ab : Points es L a b
  ac : Points es L a c
  ad : Points es L a d
  bc : Points es L b c
  bd : Points es L b d
  cd : Points es L c d

variable {es : History} {L R : List Nat} {a b c d t : Nat}

theorem Ordered.caps (o : Ordered es L a b c d) (w : Setup es L [a,b,c,d] t) :
    sends es [a,b,c,d] a ≤ 0 ∧ sends es [a,b,c,d] b ≤ 1 ∧
    sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 3 := by
  have loop (i : Nat) : (i,i) ∉ es := fun edge => (w.hi _ edge).2.2 rfl
  have ba := (Exists.choose_spec o.ab).rev
  have ca := (Exists.choose_spec o.ac).rev
  have da := (Exists.choose_spec o.ad).rev
  have cb := (Exists.choose_spec o.bc).rev
  have db := (Exists.choose_spec o.bd).rev
  have dc := (Exists.choose_spec o.cd).rev
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp [sends,List.filter_cons,loop,ba,ca,da,cb,db,dc]
  all_goals repeat' first | split | simp

private theorem point_of_complete (w : Setup es L R t) (full : CompletePairs es R)
    (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b) (rev : (b,a) ∉ es) :
    Points es L a b := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp w.nd
  have awayA : a ∉ L := fun h => sep a ha a h rfl
  have awayB : b ∉ L := fun h => sep b hb b h rfl
  have base : Loose es L a b :=
    ⟨fun _ h => (w.hi _ h).2.2,w.hf,by simp [ne,awayA,awayB,nd],w.ho,w.hc⟩
  exact Gate.direct base ((full a ha b hb ne).resolve_right rev)

/-- With no hidden label among the distinguished rows, direct edges
admit a topological order. Completeness supplies every cut in that order. -/
theorem complete_order (w : Setup es L R t) (four : R.length = 4)
    (cl : Clear es R) (full : CompletePairs es R) :
    ∃ a b c d, [a,b,c,d].Perm R ∧ Ordered es L a b c d := by
  have nd := (List.nodup_append.mp w.nd).1
  obtain ⟨T,p,forward⟩ :=
    direct_order w.hi w.hf (fun x y hx hy => cl x hx y hy) nd
  have len := p.length_eq.trans four
  match T with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  | [a,b,c,d] =>
    have distinct := p.symm.nodup nd
    have ar : a ∈ R := p.subset (by simp)
    have br : b ∈ R := p.subset (by simp)
    have cr : c ∈ R := p.subset (by simp)
    have dr : d ∈ R := p.subset (by simp)
    simp [List.pairwise_cons] at forward
    simp at distinct
    exact ⟨a,b,c,d,p,
      point_of_complete w full ar br distinct.1.1 forward.1.1,
      point_of_complete w full ar cr distinct.1.2.1 forward.1.2.1,
      point_of_complete w full ar dr distinct.1.2.2 forward.1.2.2,
      point_of_complete w full br cr distinct.2.1.1 forward.2.1.1,
      point_of_complete w full br dr distinct.2.1.2 forward.2.1.2,
      point_of_complete w full cr dr distinct.2.2 forward.2.2⟩

end RA.Quad
