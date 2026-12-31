import RestrictedAddition.GeneralPrepare
import RestrictedAddition.GeneralSolve

namespace RA.General.Frame
open Pair Grouped Gate

variable (f : Frame)

def later (r i : Nat) (T : Space) : Prop :=
  ∀ s ∈ f.R, f.R.idxOf r < f.R.idxOf s → path i s f.es → T (unit f.R s)

def route (r : Nat) : Prop := f.Route r (f.later r) (unit f.R r) (Shape f.R r)

def ordered := ∀ u ∈ f.R, ∀ v ∈ f.R, f.R.idxOf u < f.R.idxOf v → Strong f.es f.L u v

variable {f} {t : Nat}

private theorem loose {x y : Nat} (w : Setup f.es f.L f.R t)
    (hx : x ∈ f.R) (hy : y ∈ f.R) (ne : x ≠ y) : Loose f.es f.L x y := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp w.nd
  have nx : x ∉ f.L := fun h => sep x hx x h rfl
  have ny : y ∉ f.L := fun h => sep y hy y h rfl
  exact ⟨fun _ h => (w.hi _ h).2.2,w.hf,by simp [ne,nx,ny,nd],w.ho,w.hc⟩

private theorem other {R : List Nat} (nd : R.Nodup) (big : 2 ≤ R.length) (r : Nat) :
    ∃ s ∈ R, r ≠ s := by
  match R with
  | [] | [_] => simp at big
  | a::b::_ =>
    by_cases h : r = a
    · have ne : a ≠ b := fun p => (List.nodup_cons.mp nd).1 (by simp [p])
      exact ⟨b,by simp,h ▸ ne⟩
    · exact ⟨a,by simp,h⟩

private theorem backward (R : List Nat) (P : Nat → Prop)
    (step : ∀ r ∈ R, (∀ s ∈ R, R.idxOf r < R.idxOf s → P s) → P r) :
    ∀ r ∈ R, P r := by
  have h (n : Nat) : ∀ r ∈ R, R.length - R.idxOf r ≤ n → P r := by
    induction n with
    | zero =>
      intro r hr _
      have := List.idxOf_lt_length_iff.mpr hr
      omega
    | succ n ih =>
      intro r hr le
      exact step r hr (fun s hs lt => ih s hs (by omega))
  exact fun r hr => h R.length r hr (by omega)

theorem routes (w : Setup f.es f.L f.R t) (big : 2 ≤ f.R.length) (links : f.ordered) :
    ∀ r ∈ f.R, f.route r := by
  apply backward
  intro r hr ih p hp pe
  obtain ⟨b,hb,ne⟩ := other (List.nodup_append.mp w.nd).1 big r
  have base := loose (f:=f) w hr hb ne
  have fit : f.localSpace r p (basis r) :=
    fun i hi z => f.allow_basis (area_nosend_loose base _ i hi z)
  have pick (s : Nat) (hs : s ∈ f.R) (lt : f.R.idxOf r < f.R.idxOf s) :
      ∃ y, (f.localSpace r p y ∨ f.paid r p (f.later r) y) ∧ Shape f.R s y := by
    have neq : r ≠ s := by rintro rfl; omega
    exact transfer (f:=f) (later:=f.later r) (next:=f.later s)
      (loose w hr hs neq) (links r hr s hs lt) hp pe (ih s hs lt)
      (fun _ _ k => k s hs lt)
      (fun _ _ k u hu l => k u hu (Nat.lt_trans lt l))
      (fun _ h => f.allow_basis h) (basis_shape f.R s) (unit_ok hs).2
  obtain ⟨x,sx,sh,rel⟩ := solve hr (f.lc _ _) (f.payc _ _ _) fit pick
  exact ⟨x,sh,make (f:=f) base (fun _ _ k s hs _ => k s hs)
    (fun _ _ k => k r hr) sx rel⟩

theorem recover (ro : ∀ r ∈ f.R, f.route r) {i : Nat} (hi : i ∈ f.L)
    (T : Space) (cv : f.covers i T) (h : ∀ r ∈ f.R, hidden f.es i r → T (unit f.R r)) :
    f.known i T := by
  refine backward f.R (fun r => path i r f.es → T (unit f.R r)) ?_
  intro r hr ih
  exact Route.recover (ro r hr) hi T cv ih (h r hr)

end RA.General.Frame

