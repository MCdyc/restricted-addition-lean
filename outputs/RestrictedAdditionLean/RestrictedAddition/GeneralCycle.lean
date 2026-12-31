import RestrictedAddition.LocalMinimum
import RestrictedAddition.OuterMiddle

namespace RA.General
open Grouped Pair Gate

/-- Requiring u before v means that the opposite order is impossible. -/
def Forces (p : Nat → Nat → Prop) (u v : Nat) := u ≠ v ∧ ¬p v u

def Fits (p : Nat → Nat → Prop) (D : List Nat) :=
  ∃ W : List Nat, W.Perm D ∧ W.Pairwise p

/-- Minimal failure of a simultaneous order, with no restriction on the
number of vertices and no assumption that the relation is total. -/
structure Circuit (p : Nat → Nat → Prop) (D : List Nat) : Prop where
  nd : D.Nodup
  bad : ¬Fits p D
  proper : ∀ {B : List Nat}, B.Nodup → B ⊆ D → B.length < D.length → Fits p B

variable {p : Nat → Nat → Prop} {D R B L : List Nat} {x y z t δ : Nat} {es : History}

theorem find_circuit (nd : R.Nodup) (no : ¬Fits p R) :
    ∃ D, D ⊆ R ∧ Circuit p D := by
  obtain ⟨k,⟨D,rfl,sub,dn,bad⟩,mini⟩ := least_of_example
    (fun k => ∃ D : List Nat, D.length = k ∧ D ⊆ R ∧ D.Nodup ∧ ¬Fits p D)
    ⟨_,R,rfl,List.Subset.refl _,nd,no⟩
  refine ⟨D,sub,dn,bad,?_⟩
  intro B bn bs lt
  exact Classical.byContradiction (fun n => mini _ lt ⟨B,rfl,List.Subset.trans bs sub,bn,n⟩)

namespace Circuit

theorem nonempty (c : Circuit p D) : D ≠ [] := by
  rintro rfl
  exact c.bad ⟨[],.refl _,.nil⟩

private theorem rev_fit (fit : Fits p B) : Fits (fun a b => p b a) B := by
  obtain ⟨W,pm,pw⟩ := fit
  exact ⟨W.reverse,(List.reverse_perm _).trans pm,List.pairwise_reverse.mpr pw⟩

theorem flip (c : Circuit p D) : Circuit (fun a b => p b a) D :=
  ⟨c.nd,fun h => c.bad (rev_fit h),fun nd sub lt => rev_fit (c.proper nd sub lt)⟩

theorem remove (c : Circuit p D) (hx : x ∈ D) : Fits p (D.erase x) :=
  c.proper (c.nd.erase x) List.erase_subset
    (by rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega)

theorem incoming (c : Circuit p D) (hx : x ∈ D) : ∃ y ∈ D, Forces p y x := by
  obtain ⟨W,pm,pw⟩ := c.remove hx
  apply Classical.byContradiction
  intro no
  refine c.bad ⟨x::W,List.cons_perm_iff_perm_erase.mpr ⟨hx,pm⟩,List.pairwise_cons.mpr ⟨?_,pw⟩⟩
  intro y hy
  have ye := pm.subset hy
  have ne : y ≠ x := fun eq => c.nd.not_mem_erase (eq ▸ ye)
  exact Classical.byContradiction fun h => no ⟨y,List.mem_of_mem_erase ye,ne,h⟩

theorem outgoing (c : Circuit p D) (hx : x ∈ D) : ∃ y ∈ D, Forces p x y := by
  obtain ⟨y,hy,ne,h⟩ := c.flip.incoming hx
  exact ⟨y,hy,ne.symm,h⟩

theorem cut (c : Circuit p D) (nd : B.Nodup) (sub : B ⊆ D)
    (ne : B ≠ []) (lt : B.length < D.length) :
    ∃ x ∈ B, (∀ z ∈ B, z ≠ x → p x z) ∧ ∃ y ∈ D, y ∉ B ∧ Forces p y x := by
  obtain ⟨W,pm,pw⟩ := c.proper nd sub lt
  cases W with
  | nil => exact (ne (List.length_eq_zero_iff.mp pm.length_eq.symm)).elim
  | cons x W =>
    have xb : x ∈ B := pm.subset List.mem_cons_self
    obtain ⟨y,hy,f⟩ := c.incoming (sub xb)
    have head : ∀ z ∈ B, z ≠ x → p x z := by
      intro z hz ne
      exact (List.pairwise_cons.mp pw).1 _ ((List.mem_cons.mp (pm.symm.subset hz)).resolve_left ne)
    refine ⟨x,xb,head,y,hy,?_,f⟩
    intro yb
    have yw := (List.mem_cons.mp (pm.symm.subset yb)).resolve_left f.1
    exact f.2 ((List.pairwise_cons.mp pw).1 y yw)

theorem unique_out (c : Circuit p D) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : Forces p x y) (xz : Forces p x z) : y = z := by
  obtain ⟨W,pm,pw⟩ := c.remove hx
  have ye := pm.symm.subset ((List.mem_erase_of_ne xy.1.symm).mpr hy)
  cases W with
  | nil => exact (List.not_mem_nil ye).elim
  | cons a W =>
    have ad := List.mem_of_mem_erase (pm.subset List.mem_cons_self)
    have ax : a ≠ x := fun eq =>
      c.nd.not_mem_erase (eq ▸ pm.subset (List.mem_cons_self (a:=a)))
    have all (b : Nat) (hb : b ∈ D) (f : Forces p x b) : b = a := by
      apply Classical.byContradiction
      intro ne
      have xe := (List.mem_erase_of_ne ax.symm).mpr hx
      have len : (D.erase a).length < D.length := by
        rw [List.length_erase_of_mem ad]
        have := List.length_pos_of_mem ad
        omega
      obtain ⟨v,hv,sink,u,hu,miss,uv⟩ := c.flip.cut (c.nd.erase a) List.erase_subset
        (List.ne_nil_of_mem xe) len
      have ua : u = a := Classical.byContradiction fun n =>
        miss ((List.mem_erase_of_ne n).mpr hu)
      subst u
      have va : v ≠ a := uv.1.symm
      by_cases vx : v = x
      · subst v
        exact f.2 (sink _ ((List.mem_erase_of_ne ne).mpr hb) f.1.symm)
      have vw := (List.mem_cons.mp
        (pm.symm.subset ((List.mem_erase_of_ne vx).mpr (List.mem_of_mem_erase hv)))).resolve_left va
      exact uv.2 ((List.pairwise_cons.mp pw).1 _ vw)
    exact (all y hy xy).trans (all z hz xz).symm


theorem unique_in (c : Circuit p D) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (yx : Forces p y x) (zx : Forces p z x) : y = z :=
  c.flip.unique_out hx hy hz ⟨yx.1.symm,yx.2⟩ ⟨zx.1.symm,zx.2⟩

theorem two (c : Circuit p D) : 2 ≤ D.length := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ c.nonempty
  obtain ⟨b,hb,ab⟩ := c.outgoing ha
  have xs : [a,b] ⊆ D := by simp [ha,hb]
  have nd : [a,b].Nodup := by simp [ab.1]
  exact nd.length_le_of_subset xs

theorem reversible (c : Circuit p D) (big : 3 ≤ D.length)
    (hx : x ∈ D) (hy : y ∈ D) (f : Forces p x y) : p x y := by
  have nd : [x,y].Nodup := by simp [f.1]
  have sub : [x,y] ⊆ D := by simp [hx,hy]
  obtain ⟨z,hz,h,_⟩ := c.cut nd sub (by simp) (by simp; omega)
  simp at hz
  rcases hz with rfl|rfl
  · exact h _ (by simp) (Ne.symm f.1)
  · exact (f.2 (h _ (by simp) f.1)).elim

theorem nontrivial (c : Circuit p D)
    (total : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → p u v ∨ p v u) :
    3 ≤ D.length := by
  have two := c.two
  apply Nat.le_of_not_lt
  intro lt
  match D with
  | [] | [_] | _::_::_::_ => simp at * <;> omega
  | [a,b] =>
    have ne : a ≠ b := by simpa using c.nd
    rcases total a (by simp) b (by simp) ne with ab|ba
    · exact c.bad ⟨[a,b],.refl _,by simp [ab]⟩
    · exact c.bad ⟨[b,a],List.Perm.swap a b [],by simp [ba]⟩

end Circuit

theorem fits_compatible (f : Fits (Strong es L) R) :
    ∃ W : List Nat, W.Perm R ∧ Compatible es L W := by
  obtain ⟨W,pm,ord⟩ := f
  refine ⟨W,pm,?_⟩
  intro x hx y hy lt
  have ix := List.idxOf_lt_length_of_mem hx
  have iy := List.idxOf_lt_length_of_mem hy
  simpa only [List.getElem_idxOf ix,List.getElem_idxOf iy] using ord.rel_getElem_of_lt ix iy lt

theorem circuit_of_loss {V : List Nat} {h : Nat} (b : Loss V es h)
    (pm : (R++L).Perm V) (hc : CleanRows es L) :
    ∃ D, D ⊆ R ∧ Circuit (Strong es L) D := by
  apply find_circuit (List.nodup_append.mp (pm.symm.nodup b.1)).1
  intro fit
  obtain ⟨W,pw,ok⟩ := fits_compatible fit
  exact Nat.not_le_of_lt b.2.2.2.2
    (overflow b.1 b.2.1 b.2.2.1 b.2.2.2.1 ((pw.append_right L).trans pm) hc ok)

theorem circuit_of_critical (c : Realize.Critical es L R t δ) :
    ∃ D, D ⊆ R ∧ Circuit (Strong es L) D := by
  apply find_circuit (List.nodup_append.mp c.setup.nd).1
  intro fit
  obtain ⟨W,pw,ok⟩ := fits_compatible fit
  exact c.incompatible pw ok

end RA.General
