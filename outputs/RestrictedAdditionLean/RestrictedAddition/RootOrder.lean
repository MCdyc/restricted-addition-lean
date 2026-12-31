import RestrictedAddition.GeneralGap

namespace RA.General
open Pair Grouped Gate

/-- Each ordinary root can choose its own target. The choice can vary
with the root, without a common prefix for all roots of r. -/
def Handles (es : History) (L : List Nat) (r s : Nat) : Prop :=
  ∀ p ∈ L, (p,r) ∈ es →
    (Cargo es L r (fun j => j = p) (Knows es s) ∨
      ∃ x ∈ L, Zone es L s x ∧ Cargo es L r (fun j => j = p) (Knows es x)) ∨
    NoSend L es s (Root es L r p)

variable {es : History} {L R D : List Nat} {r s : Nat}

theorem handles_of_strong (h : Strong es L r s) : Handles es L r s := by
  obtain ⟨l,z,miss⟩ := h
  intro p hp _
  by_cases sel : Parents l r p
  · left
    have shrink {x : Nat} (h : Cargo es L r (Parents l r) (Knows es x)) :
        Cargo es L r (fun j => j = p) (Knows es x) := by
      rintro j hj rfl
      exact h j hj sel
    rcases z.pass with a|⟨x,hx,zone,b⟩
    · exact .inl (shrink a)
    · exact .inr ⟨x,hx,zone,shrink b⟩
  · right
    exact fun i hi z' => miss i hi (area_mono (fun j eq => by subst j; exact sel) z')

/-- Direct transfers are checked by their count alone. They need not
all point forward in the chosen order. -/
structure RootOrder (es : History) (L R : List Nat) : Prop where
  caps : ∀ v ∈ R, sends es R v ≤ R.idxOf v
  links : ∀ u ∈ R, ∀ v ∈ R, R.idxOf u < R.idxOf v → Handles es L u v

namespace RootOrder
open Frame

variable {f : Frame} {p u : Nat} {later next : Later} {e v : Vec} {shape : Space}

private theorem step (base : Loose f.es f.L r s) (points : Handles f.es f.L r s)
    (hp : p ∈ f.L) (pe : (p,r) ∈ f.es)
    (rte : f.Route s next e shape)
    (unit : ∀ i T, later i T → path i s f.es → T e)
    (tail : ∀ i T, later i T → next i T)
    (av : ∀ i, (s,i) ∉ f.es → f.allowed i v)
    (vs : shape v) (es' : shape e) :
    ∃ y, (f.localSpace r p y ∨ f.paid r p later y) ∧ shape y := by
  rcases points p hp pe with yes | miss
  · rcases yes with h | ⟨x,hx,⟨u,q,j,eq,hj,_,back⟩,h⟩
    · exact ⟨e,.inr fun i hi a T _ t => unit i T t (feed_cargo (I:=fun j => j=p) base hp pe rfl h hi a),es'⟩
    have je : (j,s) ∈ f.es := by rw [eq]; simp
    have zx : Root f.es f.L s j x := ⟨u,q,j,eq,hj,rfl,back⟩
    obtain ⟨y,shape',b⟩ := rte j hj je
    refine ⟨y,.inr ?_,shape'⟩
    intro i hi a T w t
    rcases enter base.hc hx zx (feed_cargo (I:=fun j => j=p) base hp pe rfl h hi a) with mem | ext
    · exact w.2 y (b.mark i mem)
    · have sr : Loose f.es f.L s r :=
        ⟨base.hi,base.hf,(List.Perm.swap s r f.L).nodup base.nd,base.ho,base.hc⟩
      exact (b.code i hi (.inr ext) T w (tail i T t)).mpr (unit i T t (crosses sr hi ext))
  · refine ⟨v,.inl ?_,vs⟩
    intro i hi z'
    exact av i (miss i hi z')


variable {t : Nat}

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

theorem build_routes (w : Setup f.es f.L f.R t) (big : 2 ≤ f.R.length) (ord : RootOrder f.es f.L f.R) :
    ∀ r ∈ f.R, f.route r := by
  apply backward
  intro r hr ih p hp pe
  obtain ⟨b,hb,ne⟩ := other (List.nodup_append.mp w.nd).1 big r
  have base := Outer.loose w hr hb ne
  have fit : f.localSpace r p (basis r) :=
    fun i hi z => f.allow_basis (area_nosend_loose base _ i hi z)
  have pick (s : Nat) (hs : s ∈ f.R) (lt : f.R.idxOf r < f.R.idxOf s) :
      ∃ y, (f.localSpace r p y ∨ f.paid r p (f.later r) y) ∧ Shape f.R s y := by
    have neq : r ≠ s := by rintro rfl; omega
    exact step (f:=f) (later:=f.later r) (next:=f.later s)
      (Outer.loose w hr hs neq) (ord.links r hr s hs lt) hp pe (ih s hs lt)
      (fun _ _ k => k s hs lt)
      (fun _ _ k u hu l => k u hu (Nat.lt_trans lt l))
      (fun _ h => f.allow_basis h) (basis_shape f.R s) (unit_ok hs).2
  obtain ⟨x,sx,sh,rel⟩ := solve hr (f.lc _ _) (f.payc _ _ _) fit pick
  exact ⟨x,sh,make (f:=f) base (fun _ _ k s hs _ => k s hs)
    (fun _ _ k => k r hr) sx rel⟩


theorem algebra {es : History} {L R : List Nat} {t : Nat} (w : Setup es L R t)
    (big : 2 ≤ R.length)
    (ord : RootOrder es L R) :
    ∃ X : Nat → Pred, (∀ v ∈ R, ∀ i ∈ L, X v i → sends es R i ≤ R.idxOf v) ∧
      (∀ i ∈ L, (R.map (fun v => Tri.bit (Parents es v i))).sum ≤
        (R.map (fun v => Quad.value es L v (X v) i)).sum) := by
  let f : Frame := ⟨es,L,R⟩
  have nd := (List.nodup_append.mp w.nd).1
  have ro := build_routes (f:=f) w big ord
  exact ⟨f.X,fun v _ i hi => f.slots nd i hi (R.idxOf v),f.pointwise nd ro⟩


theorem score (w : Setup es L R t) (big : 2 ≤ R.length)
    (links : RootOrder es L R) :
    (R.map (deg es)).sum ≤ (L.map (room es R t)).sum + unitBound R.length R.length := by
  obtain ⟨X,pt,localPay⟩ := algebra w big links
  exact Nat.le_trans (general_count w (links.caps) localPay)
    (Nat.add_le_add_right (general_charge w big pt) _)


theorem of_compatible (w : Setup es L R t) (a : Compatible es L R) : RootOrder es L R :=
  ⟨a.caps w,fun u hu v hv lt => handles_of_strong (a u hu v hv lt)⟩

theorem impossible {δ : Nat} (c : Realize.Critical es L R t δ) (pm : D.Perm R) :
    ¬RootOrder es L D := by
  intro ord
  have sz := pm.length_eq
  have big := c.four
  have bound := score (Gate.setup_perm c.setup pm) (by omega) ord
  have eq : room es D t = room es R t := by
    funext i
    unfold room sends
    rw [sz,(pm.filter _).length_eq]
  rw [eq,sz,(pm.map _).sum_nat] at bound
  exact c.bad bound

end RootOrder
end RA.General
