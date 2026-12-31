import RestrictedAddition.QuadZero
import RestrictedAddition.FanDefs

namespace RA.Quad
open Pair Gate Grouped

variable {es fs : History} {V L R T : List Nat} {a b c d h t : Nat}

def Scored (es : History) (L R : List Nat) (t : Nat) : Prop :=
  ∃ a b c d, [a,b,c,d].Perm R ∧ deg es a + deg es b + deg es c + deg es d ≤
    (L.map (room es [a,b,c,d] t)).sum + 6

theorem Scored.perm (p : R.Perm V) (h : Scored es L R t) : Scored es L V t := by
  obtain ⟨a,b,c,d,q,cost⟩ := h
  exact ⟨a,b,c,d,q.trans p,cost⟩

theorem Scored.of_order (w : Setup es L R t) (cl : Clear es R)
    (ord : Transitive es L R) : Scored es L R t := by
  obtain ⟨a,b,c,d,pm,o⟩ := ord
  exact ⟨a,b,c,d,pm,Frame.via_routes (f:=⟨es,L,a,b,c,d⟩) (setup_perm w pm) o
    (clear_perm pm cl)⟩

theorem Scored.finish (w : Setup es L R t) (small : R.length ≤ t+1)
    (z : Scored es L R t) :
    ((R++L).map (deg es)).sum ≤ unitBound (R.length+L.length) (t+1) := by
  obtain ⟨a,b,c,d,pm,cost⟩ := z
  have len : [a,b,c,d].length = 4 := rfl
  have pay := room_finish (setup_perm w pm) (by rw [pm.length_eq]; exact small)
  rw [len,show unitBound 4 4 = 6 from rfl] at pay
  rw [← ((pm.append_right L).map (deg es)).sum_nat,← pm.length_eq,len,
    List.map_append,List.sum_append]
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

/-- A property of the internal directed graph of the four rows, independent
of the size of the ordinary part and of every event time. -/
def Pays (es : History) (R : List Nat) : Prop :=
  ∀ {fs : History} {T : List Nat} {t : Nat},
    Setup fs T R t → Clear fs R →
    (∀ x ∈ R, ∀ y ∈ R, (x,y) ∈ fs ↔ (x,y) ∈ es) → Scored fs T R t

theorem Pays.perm (p : R.Perm V) (ok : Pays es R) : Pays es V := by
  intro fs T t w cl eq
  exact Scored.perm p (ok (setup_perm w p) (clear_perm p cl)
    (fun x hx y hy => eq x (p.subset hx) y (p.subset hy)))

theorem Pays.overflow (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (cl : Gate.Clear es R) (ok : Pays es R) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  obtain ⟨_,T,t,w,small,_,⟨tail,rfl,ft⟩,cost⟩ := pad_any nd hi hf pos p hc
  have clear : Clear (es++tail) R := by
    intro x hx y hy ne xy
    have xv := p.subset (List.mem_append_left L hx)
    exact List.mem_append.mpr (.inl (cl x hx y hy ne (Gate.restrict_path hi ft xv xy)))
  have := Scored.finish w small (ok w clear (by
    intro x hx y _
    simp [ft x (p.subset (List.mem_append_left L hx)) y]))
  omega

end RA.Quad
