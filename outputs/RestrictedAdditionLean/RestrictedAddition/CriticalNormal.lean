import RestrictedAddition.RowRetention
import RestrictedAddition.HiddenSync

namespace RA.Realize
open Grouped

variable {L R : List Nat} {es fs : History} {t δ x : Nat}

/-- Shrinking the support by reordering preserves all three parts of
criticality, including the exact discrepancy. -/
theorem Critical.shrink (c : Critical es L R t δ) (p : fs.Perm es)
    (sub : ∀ i j, path i j fs → path i j es) : Critical fs L R t δ := by
  have w := c.setup
  have fr : fresh fs := by
    apply p.symm.pairwise w.hf
    intro a b eq
    exact ⟨Ne.symm eq.1,fun z => eq.2 (congrArg Prod.swap z.symm)⟩
  have de : deg fs = deg es := by
    funext i
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (senders_nodup fr i) (senders_nodup w.hf i)).mpr
    intro a
    rw [mem_senders,mem_senders,p.mem_iff]
  have se : sends fs R = sends es R := by
    funext i
    unfold sends
    congr 1
    apply List.filter_congr
    intro j _
    simp [p.mem_iff]
  refine ⟨⟨fun e he => w.hi _ (p.subset he),fr,w.nd,?_,?_,?_⟩,c.small,c.pos,?_,c.mini,c.miniL⟩
  · exact w.ho.imp (fun t e => t (p.subset e))
  · exact fun i j hj ne hit => p.symm.subset (w.hc i j hj ne (sub _ _ hit))
  · intro y hy
    obtain ⟨S,h,size⟩ := w.cap y hy
    exact ⟨S,fun i a => h i (sub _ _ a),size⟩
  · have eq : room fs R t = room es R t := by funext i; unfold room; rw [de,se]
    rw [eq,de]
    exact c.eq

theorem Critical.normalize (c : Critical es L R t δ) :
    ∃ f : History, f.Perm es ∧ (∀ i j, path i j f → path i j es) ∧
      Critical f L R t δ ∧ PrefixRigid (R++L) f := by
  obtain ⟨f,p,sub,rig⟩ := normalize_prefixes (R++L) es
  exact ⟨f,p,sub,c.shrink p sub,rig⟩

/-- Every designated row has a first indirect delivery whose interior
contains an entire decreasing return. The same ordering works for all rows. -/
theorem Critical.locked (c : Critical es L R t δ) (rig : PrefixRigid (R++L) es)
    (hx : x ∈ R) : ∃ y ∈ R++L, y ≠ x ∧ (y,x) ∉ es ∧ LockedRoute y x es := by
  obtain ⟨y,hy,ne,hit,abs⟩ := c.hidden_row hx
  exact ⟨y,hy,ne,abs,rig.locked c.setup.hi c.setup.hf hy
    (List.mem_append_left _ hx) ne abs hit⟩

/-- With no hidden internal pair, every such cycle needs an ordinary source. -/
theorem Critical.locked_ordinary (c : Critical es L R t δ) (rig : PrefixRigid (R++L) es)
    (cl : Gate.Clear es R) (hx : x ∈ R) :
    ∃ y ∈ L, (y,x) ∉ es ∧ LockedRoute y x es := by
  obtain ⟨y,hy,ne,hit,abs⟩ := c.hidden_row hx
  have yl := (List.mem_append.mp hy).resolve_left (fun h => abs (cl y h x hx ne hit))
  exact ⟨y,yl,abs,rig.locked c.setup.hi c.setup.hf hy
    (List.mem_append_left _ hx) ne abs hit⟩

/-- Every distinguished target needs at least one unit of slack over its
direct in-degree. -/
theorem Critical.slack (c : Critical es L R t δ) (hx : x ∈ R) :
    deg es x + 2 ≤ width (R++L) es x ∧ deg es x < t := by
  obtain ⟨y,_,ne,hit,abs⟩ := c.hidden_row hx
  have xv := List.mem_append_left L hx
  obtain ⟨lo,eq⟩ := degree_width c.setup.nd c.setup.hi c.setup.hf xv
  have neq : deg es x + 1 ≠ width (R++L) es x := fun h => abs (eq h y ne hit)
  have hi := (width_spec c.setup.nd c.setup.hi xv).mpr (c.setup.cap x xv)
  omega

end RA.Realize
