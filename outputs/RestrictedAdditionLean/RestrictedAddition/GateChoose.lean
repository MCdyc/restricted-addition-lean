import RestrictedAddition.GateAlternative
import RestrictedAddition.GateLast
import RestrictedAddition.GateAt

namespace RA.Gate
open Pair Grouped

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

private theorem clear_perm {es : History} {R S : List Nat}
    (p : S.Perm R) (cl : Clear es R) : Clear es S :=
  fun x hx y hy => cl x (p.subset hx) y (p.subset hy)

private theorem free_perm {es s : History} {L R S : List Nat}
    (p : S.Perm R) (free : EventFree es L R s) : EventFree es L S s := by
  rintro e he ⟨x,hx,y,hy,h⟩
  exact free e he ⟨x,p.subset hx,y,p.subset hy,h⟩

/-- Choose the last event in the full history before relabelling the
three exceptional vertices. With no events the original order suffices. -/
theorem choose {es : History} {L : List Nat} {a b c t : Nat}
    (w : Setup es L [a,b,c] t) (cl : Clear es [a,b,c]) :
    ∃ x y z, [x,y,z].Perm [a,b,c] ∧
      ((Points es L x y ∧ Points es L x z ∧ Points es L y z) ∨
        (Pivot es L x y z ∧ (z,x) ∉ es)) := by
  rcases last_match (Event es L [a,b,c]) es with no |
    ⟨l,s,⟨p,q⟩,eq,⟨x,hx,y,hy,ne,hq,hit⟩,free⟩
  · exact ⟨a,b,c,List.Perm.refl _,.inl (no_event w no)⟩
  · change q = y at hq
    subst q
    obtain ⟨z,perm⟩ := third_vertex rfl hx hy ne
    obtain ⟨i,j,k,pm,h⟩ := at_event (setup_perm w perm) (clear_perm perm cl)
      eq (free_perm perm free) hit
    exact ⟨i,j,k,pm.trans perm,h⟩

end RA.Gate
