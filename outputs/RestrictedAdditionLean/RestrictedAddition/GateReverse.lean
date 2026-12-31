import RestrictedAddition.GateAlong
import RestrictedAddition.GateCycle
import RestrictedAddition.GateUnique

namespace RA.Gate
open Pair Grouped

/-- A forced direction is realized by the actual edge or by two
successive events at an unused pair, with no later reverse contact. -/
structure OneWay (es : History) (L : List Nat) (a b : Nat) : Prop where
  dir : Arrow es L a b
  never : ¬ Arrow es L b a
  rev : (b,a) ∉ es
  gap : (a,b) ∉ es → Gap es L a b

/-- Name the three rows so the unique hidden transfer C to B goes
against B to C. The two remaining reverse directions cannot even
transmit labels. -/
def ReverseCycle (es : History) (L R : List Nat) : Prop :=
  ∃ a b c, [a,b,c].Perm R ∧ hidden es c b ∧
    OneWay es L a b ∧ OneWay es L b c ∧ OneWay es L c a ∧
    ¬path b a es ∧ ¬path a c es ∧
    (path a b es → (a,b) ∈ es) ∧
    (path b c es → (b,c) ∈ es) ∧
    (path c a es → (c,a) ∈ es)

variable {es : History} {L R : List Nat} {a b c t : Nat}

theorem ReverseCycle.forced (h : ReverseCycle es L R) : ForcedCycle es L R := by
  obtain ⟨x,y,z,p,_,h1,h2,h3,_⟩ := h
  exact ⟨x,y,z,p,h1.dir,h2.dir,h3.dir,h1.never,h2.never,h3.never⟩

private theorem flip (lab : Loose es L a b) : Loose es L b a :=
  ⟨lab.hi,lab.hf,(List.Perm.swap b a L).nodup lab.nd,lab.ho,lab.hc⟩

private theorem lock (lab : Loose es L a b) (ab : Arrow es L a b)
    (no : ¬Arrow es L b a) : OneWay es L a b :=
  ⟨ab,no,(Exists.choose_spec ab).1.rev,fun h => gap_of_forced (flip lab) h no⟩



private theorem third_vertex {R : List Nat} {x y : Nat} (size : R.length = 3)
    (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y) : ∃ z, [x,y,z].Perm R := by
  have rest := (List.mem_erase_of_ne ne.symm).mpr hy
  have pm : (x :: y :: (R.erase x).erase y).Perm R :=
    ((List.perm_cons_erase rest).symm.cons x).trans (List.perm_cons_erase hx).symm
  have len := pm.length_eq
  rw [List.length_cons,List.length_cons,size] at len
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp
    (show ((R.erase x).erase y).length = 1 by omega)
  rw [hz] at pm
  exact ⟨z,pm⟩


theorem reverse_cycle (w : Setup es L R t) (three : R.length = 3)
    (single : SingleHidden es R) (no : ¬ Sorted es L R) (against : ¬ Along es L R) :
    ReverseCycle es L R := by
  obtain ⟨c,hc,b,hb,cb,hid,only⟩ := single
  obtain ⟨a,cbap⟩ := third_vertex three hc hb cb
  have bcap : [b,c,a].Perm R := (List.Perm.swap c b [a]).trans cbap
  have abcp : [a,b,c].Perm R := (List.Perm.swap b a [c]).trans
    (((List.Perm.swap c a []).cons b).trans bcap)
  have acbp : [a,c,b].Perm R := ((List.Perm.swap b c []).cons a).trans abcp
  have bacp : [b,a,c].Perm R := (List.Perm.swap a b [c]).trans abcp
  have cabp : [c,a,b].Perm R := (List.Perm.swap a c [b]).trans acbp
  have ha : a ∈ R := abcp.subset (by simp)
  have nd := abcp.symm.nodup (List.nodup_append.mp w.nd).1
  simp at nd
  obtain ⟨lab,lac,lbc,lcb⟩ := Tour.loose_triple (D:=[]) w abcp
  have direct {x y : Nat} (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y)
      (other : x ≠ c ∨ y ≠ b) (p : path x y es) : (x,y) ∈ es := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨rfl,rfl⟩ := only x hx y hy ne ⟨p,miss⟩
    simp at other
  have db := direct hb hc cb.symm (.inl cb.symm)
  have ncb : ¬ Arrow es L c b := by
    intro h
    exact against ⟨c,b,a,cbap,hid,h,fun p => (Exists.choose_spec h).1.rev (db p)⟩
  have bc := (arrow_total lbc lcb).resolve_right ncb
  have nba : ¬ Arrow es L b a := by
    intro ba
    rcases arrow_total lac (flip lac) with ac | ca
    · exact no ⟨b,a,c,bacp,ba,bc,ac⟩
    · exact no ⟨b,c,a,bcap,bc,ba,ca⟩
  have ab := (arrow_total lab (flip lab)).resolve_right nba
  have nac : ¬ Arrow es L a c := fun ac => no ⟨a,b,c,abcp,ab,ac,bc⟩
  have ca := (arrow_total lac (flip lac)).resolve_left nac
  have e := lock lab ab nba
  have f := lock (flip lac) ca nac
  exact ⟨a,b,c,abcp,hid,e,lock lbc bc ncb,f,
    fun h => e.rev (direct hb ha (Ne.symm nd.1.1) (.inl cb.symm) h),
    fun h => f.rev (direct ha hc nd.1.2 (.inl nd.1.2) h),
    direct ha hb nd.1.1 (.inl nd.1.2),db,direct hc ha (Ne.symm nd.1.2) (.inr nd.1.1)⟩

end RA.Gate
