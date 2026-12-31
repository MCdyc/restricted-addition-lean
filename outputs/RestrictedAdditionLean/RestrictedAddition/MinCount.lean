import RestrictedAddition.QuadSelect

namespace RA.MinCount
open Pair Quad

variable {V : List Nat} {es : History} {k h : Nat}

/-- Sum a constant upper bound over a vertex set. -/
private theorem add_each (V : List Nat) (f g j : Nat → Nat) (c : Nat)
    (le : ∀ x ∈ V, f x + g x + j x ≤ c) :
    (V.map f).sum + (V.map g).sum + (V.map j).sum ≤ V.length * c := by
  induction V with
  | nil => simp
  | cons x V ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp le
    have := ih v
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Double count the incidences described by p. -/
private theorem transpose (V W : List Nat) (p : Nat → Nat → Bool) :
    (V.map (fun x => (W.filter (p x)).length)).sum =
      (W.map (fun i => (V.filter (fun x => p x i)).length)).sum := by
  induction W with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons i W ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction V with
    | nil => simp
    | cons x V hs =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons] at hs ⊢
      split <;> (try simp only [List.length_cons]) <;> omega

/-- Count every overflowing row which knows the deleted label.
    Include the deleted row in this count and charge its remaining surplus separately. -/
private def knownHigh (V : List Nat) (es : History) (k x i : Nat) :=
  decide (k < width V es i) && reaches x i es

private theorem erased (nd : V.Nodup) (hi : inside V es) (x : Nat) (hx : x ∈ V) :
    rowOverflow (V.erase x) (induced es (V.erase x)) k +
      (V.filter (knownHigh V es k x)).length + (width V es x - (k+1)) ≤
      rowOverflow V es k := by
  have estimate (T : List Nat) (sub : T ⊆ V.erase x) :
      (T.map (fun i => width (V.erase x) (induced es (V.erase x)) i - k)).sum +
        (T.filter (knownHigh V es k x)).length ≤
      (T.map (fun i => width V es i - k)).sum := by
    induction T with
    | nil => simp
    | cons i T ih =>
      obtain ⟨u,v⟩ := List.cons_subset.mp sub
      have rest := ih v
      have head := erase_width nd hi u
      simp only [List.map_cons,List.sum_cons,List.filter_cons,knownHigh,
        Bool.and_eq_true,decide_eq_true_eq]
      split
      · rename_i e
        simp only [List.length_cons]
        rw [ite_eq_left e.2] at head
        omega
      · omega
  have all := estimate _ (List.Subset.refl _)
  unfold rowOverflow
  have p := List.perm_cons_erase hx
  rw [(p.filter _).length_eq, (p.map (fun i => width V es i-k)).sum_nat,
      List.map_cons,List.sum_cons,List.filter_cons]
  have self : knownHigh V es k x x ↔ k < width V es x := by
    simp [knownHigh,reaches_spec,pathRefl]
  simp only [self]
  split <;> (try simp only [List.length_cons]) <;> omega

private theorem trans_cost (V : List Nat) (es : History) (k : Nat) (hk : 0 < k) :
    (V.map (fun x => (V.filter (knownHigh V es k x)).length)).sum +
    rowOverflow V es (k+1) + (k-1)*low V es k =
    2*rowOverflow V es k + (k-1)*V.length := by
  rw [transpose]
  have one (i : Nat) :
      (V.filter (fun x => knownHigh V es k x i)).length =
        if k < width V es i then width V es i else 0 := by
    by_cases big : k < width V es i <;> simp [knownHigh,big] <;> rfl
  have go (T : List Nat) :
      (T.map (fun i => (V.filter (fun x => knownHigh V es k x i)).length)).sum +
      (T.map (fun i => width V es i - (k+1))).sum +
      (k-1)*(T.filter (fun i => decide (width V es i ≤ k))).length =
      2*(T.map (fun i => width V es i - k)).sum + (k-1)*T.length := by
    induction T with
    | nil => simp
    | cons i T ih =>
      simp only [List.map_cons,List.sum_cons,one,List.length_cons,Nat.mul_succ] at ih ⊢
      rw [List.filter_cons]
      by_cases b : k < width V es i
      · simp only [b,ite_true,decide_eq_true_eq,Nat.not_le_of_gt b,ite_false]
        omega
      · simp only [b,ite_false,decide_eq_true_eq,Nat.le_of_not_gt b,ite_true,
          List.length_cons,Nat.mul_succ]
        omega
  exact go V

theorem sum_overflow (nd : V.Nodup) (hi : inside V es) (pos : 0 < k) (lt : k < V.length) :
    (V.map (fun x => rowOverflow (V.erase x) (induced es (V.erase x)) k)).sum +
      (k-1)*V.length ≤ (V.length-2)*rowOverflow V es k + (k-1)*low V es k := by
  have s := add_each V _ _ _ _ (erased (k:=k) nd hi)
  have e := trans_cost V es k pos
  have split : V.length*rowOverflow V es k =
      (V.length-2)*rowOverflow V es k + 2*rowOverflow V es k := by
    rw [← Nat.add_mul,show V.length - 2 + 2 = V.length by omega]
  rw [split] at s
  unfold rowOverflow at *
  omega

theorem correction {n : Nat} (pos : 0 < k) (lt : k < n) :
    n * unitBound (n-1) k + (k-1)*k =
    (n-2)*unitBound n k + (k-1)*n := by
  have a := unitBound_identity (n:=n-1) (m:=k) (by omega)
  have b := unitBound_identity (n:=n) (m:=k) (by omega)
  have c := unitBound_identity (Nat.le_refl k)
  have e₁ : n = (n-2)+2 := by omega
  have e₂ : n-1 = (n-2)+1 := by omega
  grind

/-- Sum the induced bounds at an arbitrary fixed threshold. Only the
    histories omitting exactly one vertex are used. -/
theorem slope (nd : V.Nodup) (hi : inside V es) (pos : 0 < k) (lt : k < V.length)
    (each : ∀ x ∈ V, (induced es (V.erase x)).length ≤ unitBound (V.erase x).length k +
      rowOverflow (V.erase x) (induced es (V.erase x)) k) :
    (V.length-2)*es.length + (k-1)*k ≤
      (V.length-2)*(unitBound V.length k + rowOverflow V es k) + (k-1)*low V es k := by
  have agg (T : List Nat) (sub : T ⊆ V) :
      (T.map (fun x => (induced es (V.erase x)).length)).sum ≤
        T.length * unitBound (V.length-1) k +
        (T.map (fun x => rowOverflow (V.erase x) (induced es (V.erase x)) k)).sum := by
    induction T with
    | nil => simp
    | cons x T ih =>
      obtain ⟨v,u⟩ := List.cons_subset.mp sub
      have one := each x v
      rw [List.length_erase_of_mem v] at one
      have := ih u
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have b := agg V (List.Subset.refl _)
  rw [drop_edges nd hi] at b
  have corr := correction pos lt
  have ov := sum_overflow nd hi pos lt
  rw [Nat.mul_add]
  omega

/-- A strict excess forces a discrete slope on both sides of the
    minimizing threshold. This holds with any size of the excess. -/
theorem slopes (nd : V.Nodup) (hi : inside V es) (large : 4 ≤ h)
    (far : h+3 ≤ V.length)
    (mini : Minimum (fun _ _ => True) V es) :
    (V.length-2)*es.length + (h-1)*h ≤
        (V.length-2)*(unitBound V.length h + rowOverflow V es h) + (h-1)*low V es h ∧
    (V.length-2)*es.length + (V.length-h)*low V es (h-1) ≤
        (V.length-2)*(unitBound V.length h + rowOverflow V es h) + (V.length-h)*(h-1) := by
  have go (k : Nat) (pos : 0 < k) (lt : k < V.length) :=
    slope nd hi pos lt (fun x hx =>
      mini _ List.erase_subset (by rw [List.length_erase_of_mem hx]; omega) (nd.erase x) k pos trivial)
  refine ⟨go h (by omega) (by omega),?_⟩
  have lowstep := go (h-1) (by omega) (by omega)
  have eq := threshold_step (B:=V) (es:=es) (h:=h-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at eq
  have eq' := congrArg (fun z => (V.length-2)*z) eq
  have e₁ : V.length-2 = (V.length-h) + (h-1-1) := by omega
  have split (k : Nat) : (V.length-2)*k = (V.length-h)*k + (h-1-1)*k :=
    by rw [← Nat.add_mul,← e₁]
  simp only [Nat.mul_add] at eq'
  rw [split (h-1),split (low V es (h-1))] at eq'
  simp only [Nat.mul_add] at lowstep ⊢
  omega

theorem gaps (nd : V.Nodup) (hi : inside V es) (large : 4 ≤ h) (far : h+3 ≤ V.length)
    (mini : Minimum (fun _ _ => True) V es)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    V.length-2 ≤ (h-1)*(low V es h - h) ∧
    V.length-2 ≤ (V.length-h)*(h-1-low V es (h-1)) := by
  obtain ⟨x,y⟩ := slopes nd hi large far mini
  have inc := Nat.mul_le_mul_left (V.length-2) bad
  rw [Nat.mul_succ] at inc
  constructor <;> rw [Nat.mul_sub] <;> omega

theorem count_level (V : List Nat) (es : History) (pos : 0 < h) :
    low V es h = low V es (h-1) + (V.filter (fun i => decide (width V es i = h))).length := by
  let w := width V es
  have go (T : List Nat) :
      (T.filter (fun i => decide (w i ≤ h))).length =
      (T.filter (fun i => decide (w i ≤ h-1))).length +
      (T.filter (fun i => decide (w i = h))).length := by
    induction T with
    | nil => simp
    | cons i T ih =>
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
  exact go V

/-- Every minimal violation has at least five rows exactly at the threshold.
    Five is possible under the slope test only in a window of three sizes. -/
theorem five_rows (nd : V.Nodup) (hi : inside V es) (large : 4 ≤ h) (far : h+3 ≤ V.length)
    (mini : Minimum (fun _ _ => True) V es)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    h+2 ≤ low V es h ∧ low V es (h-1)+3 ≤ h ∧
    5 ≤ (V.filter (fun i => decide (width V es i = h))).length ∧
    ((V.filter (fun i => decide (width V es i = h))).length = 5 →
      2*h ≤ V.length+2 ∧ V.length ≤ 2*h) := by
  obtain ⟨a,b⟩ := gaps nd hi large far mini bad
  have al : h+2 ≤ low V es h := by
    apply Nat.le_of_not_lt
    intro no
    have u := Nat.mul_le_mul_left (h-1) (show low V es h - h ≤ 1 by omega)
    rw [Nat.mul_one] at u
    omega
  have be : low V es (h-1)+3 ≤ h := by
    apply Nat.le_of_not_lt
    intro no
    have u := Nat.mul_le_mul_left (V.length-h) (show h-1-low V es (h-1) ≤ 1 by omega)
    rw [Nat.mul_one] at u
    omega
  have count := count_level V es (show 0 < h by omega)
  refine ⟨al,be,by omega,?_⟩
  intro eq
  rw [show low V es h - h = 2 by omega] at a
  rw [show h-1-low V es (h-1) = 2 by omega] at b
  omega

open Grouped

/-- Total deficit of all rows narrower than h. -/
def deficit (V : List Nat) (es : History) (h : Nat) :=
  (V.map (fun x => h - width V es x)).sum

theorem split_width (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    {i : Nat} (iv : i ∈ V) :
    width V es i = deg es i + 1 + unseen es (V.erase i) i := by
  let direct := i :: senders i es
  let extra := (V.erase i).filter (fun x => reaches x i es && !decide ((x,i) ∈ es))
  let known := V.filter (fun x => reaches x i es)
  have dn : direct.Nodup := List.nodup_cons.mpr
    ⟨fun e => (hi _ (mem_senders.mp e)).2.2 rfl,senders_nodup hf i⟩
  have mem {x} : x ∈ extra ↔ x ≠ i ∧ x ∈ V ∧ path x i es ∧ (x,i) ∉ es := by
    simp [extra,nd.mem_erase_iff,reaches_spec,and_assoc]
  have all : (direct++extra).Nodup := by
    refine List.nodup_append.mpr ⟨dn,(nd.erase i).filter _,?_⟩
    intro x hx y hy xy
    subst y
    obtain ⟨ne,_,_,no⟩ := mem.mp hy
    exact (List.mem_cons.mp hx).elim ne (fun e => no (mem_senders.mp e))
  have pm : known.Perm (direct++extra) := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) all).mpr
    intro x
    simp only [List.mem_append,direct,List.mem_cons,mem_senders,mem,
      List.mem_filter,reaches_spec]
    constructor
    · rintro ⟨xv,p⟩
      by_cases e : x = i
      · exact .inl (.inl e)
      by_cases edge : (x,i) ∈ es
      · exact .inl (.inr edge)
      exact .inr ⟨e,xv,p,edge⟩
    · rintro ((rfl|e)|⟨_,xv,p,_⟩)
      · exact ⟨iv,pathRefl _ _⟩
      · exact ⟨(hi _ e).1,pathOfEdge e⟩
      · exact ⟨xv,p⟩
  simpa only [List.length_append,List.length_cons,direct,known,extra,width,deg,unseen] using pm.length_eq

theorem budget (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (lt : h ≤ V.length) :
    es.length + indirect es V + deficit V es h =
      unitBound V.length h + rowOverflow V es h + unitBound h h := by
  have go (T : List Nat) (sub : T ⊆ V) :
      (T.map (deg es)).sum + (T.map (fun i => unseen es (V.erase i) i)).sum +
        (T.map (fun i => h - width V es i)).sum =
      T.length*(h-1) + (T.map (fun i => width V es i - h)).sum := by
    induction T with
    | nil => simp
    | cons i T ih =>
      obtain ⟨iv,ts⟩ := List.cons_subset.mp sub
      have := ih ts
      have w := split_width nd hi hf iv
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have eq := go V (List.Subset.refl _)
  rw [degree_sum_on nd hi,← unitBound_identity lt] at eq
  unfold indirect deficit rowOverflow
  omega

/-- A candidate exceeds the conjectured bound exactly when the total
    hidden-label count and total width deficit do not fill the triangle. -/
theorem excess_iff (nd : V.Nodup) (hi : inside V es) (hf : fresh es)
    (pos : 0 < h) (lt : h ≤ V.length) :
    unitBound V.length h + rowOverflow V es h < es.length ↔
      indirect es V + deficit V es h < unitBound h h := by
  have := budget nd hi hf pos lt
  omega

end RA.MinCount
