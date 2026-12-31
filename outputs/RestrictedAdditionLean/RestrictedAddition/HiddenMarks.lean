import RestrictedAddition.HiddenLocal
import RestrictedAddition.AllocationLocal

namespace RA.Grouped

private theorem hidden_cover {es : History} {L R A B : List Nat} {t x v : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (p : (A++B).Perm R)
    (size : B.length = 1 ∨ B.length = 2) (hx : x ∈ A) (hv : v ∈ B) (he : hidden es x v) :
    (B.map (deg es)).sum + 1 ≤ B.length * A.length + unitBound B.length B.length +
      (B.map (takeCount L M)).sum :=
  Nat.le_trans (hidden_local w p size hx hv he) (Nat.add_le_add_left (local_cover w m p) _)

/-- A hidden label arriving from another exceptional row consumes a
    second slot in the singleton estimate. -/
theorem hidden_one {es : History} {L R : List Nat} {t x v : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (hx : x ∈ R) (hv : v ∈ R)
    (ne : x ≠ v) (he : hidden es x v) :
    deg es v + 2 ≤ R.length + takeCount L M v := by
  have p : (R.erase v ++ [v]).Perm R :=
    List.perm_append_comm.trans (List.perm_cons_erase hv).symm
  have count := hidden_cover w m p (.inl rfl)
    ((List.mem_erase_of_ne ne).mpr hx) List.mem_cons_self he
  have len := p.length_eq
  simp [unitBound] at len count
  omega

/-- Keep the hidden source outside both rows so its extra slot survives
    the two-row estimate. -/
theorem hidden_two {es : History} {L R : List Nat} {t x v u : Nat} {M : Marks}
    (w : Setup es L R t) (m : Allocation es L R t M) (hx : x ∈ R) (hv : v ∈ R) (hu : u ∈ R)
    (xv : x ≠ v) (xu : x ≠ u) (ne : v ≠ u) (he : hidden es x v) :
    deg es v + deg es u + 4 ≤ 2 * R.length + takeCount L M v + takeCount L M u := by
  have hu' := (List.mem_erase_of_ne ne.symm).mpr hu
  have p : ((R.erase v).erase u ++ [v,u]).Perm R :=
    List.perm_append_comm.trans
      (((List.perm_cons_erase hu').symm.cons v).trans (List.perm_cons_erase hv).symm)
  have left := (List.mem_erase_of_ne xu).mpr ((List.mem_erase_of_ne xv).mpr hx)
  have count := hidden_cover w m p (.inr rfl) left List.mem_cons_self he
  have len := p.length_eq
  have two : unitBound 2 2 = 1 := by decide
  simp [two] at len count
  omega

end RA.Grouped

