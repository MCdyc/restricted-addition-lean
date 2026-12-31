import RestrictedAddition.DeleteGeneral

namespace RA.Delete
open Pair Quad Grouped

variable {V X : List Nat} {es : History} {h k i : Nat}

/-- Split the labels reaching i from X into i itself, internal
direct senders and labels arriving only by an indirect route.
A route is allowed to go through vertices outside X. -/
theorem width_split (hi : inside V es) (hf : fresh es) (nd : X.Nodup)
    (mem : i ∈ X) :
    width X es i = 1 + deg (induced es X) i + unseen es (X.erase i) i := by
  let U := (X.erase i).filter fun x => reaches x i es && !decide ((x,i) ∈ es)
  have direct {x : Nat} : x ∈ senders i (induced es X) ↔ (x,i) ∈ es ∧ x ∈ X := by
    simp [mem_senders,induced,mem]
  have hidden {x : Nat} : x ∈ U ↔ (x ≠ i ∧ x ∈ X) ∧ path x i es ∧ (x,i) ∉ es := by
    simp [U,nd.mem_erase_iff,reaches_spec]
  have no : i ∉ senders i (induced es X) := fun h => (hi _ (direct.mp h).1).2.2 rfl
  have ns := senders_nodup (show fresh (induced es X) from hf.sublist List.filter_sublist) i
  have nr : ((i :: senders i (induced es X)) ++ U).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨no,ns⟩,(nd.erase i).filter _,?_⟩
    intro x hx y hy eq
    subst y
    rcases List.mem_cons.mp hx with e | hx
    · exact (hidden.mp hy).1.1 e
    · exact (hidden.mp hy).2.2 (direct.mp hx).1
  have same := (List.perm_ext_iff_of_nodup (nd.filter (fun x => reaches x i es)) nr).mpr (by
    intro x
    rw [List.mem_filter,reaches_spec,List.mem_append,List.mem_cons,direct,hidden]
    constructor
    · rintro ⟨hx,p⟩
      by_cases e : x = i
      · exact .inl (.inl e)
      by_cases edge : (x,i) ∈ es
      · exact .inl (.inr ⟨edge,hx⟩)
      · exact .inr ⟨⟨e,hx⟩,p,edge⟩
    · rintro ((rfl|⟨e,hx⟩)|⟨⟨_,hx⟩,p,_⟩)
      · exact ⟨mem,pathRefl _ _⟩
      · exact ⟨hx,pathOfEdge e⟩
      · exact ⟨hx,p⟩)
  have eq := same.length_eq
  rw [List.length_append,List.length_cons,Nat.add_comm _ 1] at eq
  exact eq

/-- The shortage below a threshold, summed over the rows of X.
Both endpoints are in X but paths still use the whole history. -/
def shortage (X : List Nat) (es : History) (k : Nat) :=
  (X.map (fun i => k - width X es i)).sum

theorem balance (hi : inside V es) (hf : fresh es) (nd : X.Nodup)
    (pos : 0 < k) (fit : k ≤ X.length) :
    (induced es X).length + indirect es X + shortage X es k =
      unitBound X.length k + rowOverflow X es k + unitBound k k := by
  let hidden := fun i => unseen es (X.erase i) i
  have calcRows (T : List Nat) (sub : T ⊆ X) :
      (T.map (deg (induced es X))).sum + (T.map hidden).sum +
        (T.map (fun i => k - width X es i)).sum =
      T.length*(k-1) + (T.map (fun i => width X es i-k)).sum := by
    induction T with
    | nil => simp
    | cons a T ih =>
      obtain ⟨ha,hs⟩ := List.cons_subset.mp sub
      have := ih hs
      have eq : width X es a = 1 + deg (induced es X) a + hidden a :=
        width_split hi hf nd ha
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have eq := calcRows X (List.Subset.refl _)
  rw [degree_sum_on nd (inside_induced hi X),← unitBound_identity fit] at eq
  exact eq.trans (Nat.add_right_comm _ _ _)

/-- Every proper group must cover the triangular cost at every threshold.
Only indirect labels *within* the group count towards this cost. -/
theorem group (hi : inside V es) (hf : fresh es)
    (mini : Minimum (fun _ _ => True) V es) (sub : X ⊆ V)
    (proper : X.length < V.length) (nd : X.Nodup) (fit : k ≤ X.length) :
    unitBound k k ≤ indirect es X + shortage X es k := by
  by_cases pos : 0 < k
  · have valid := mini X sub proper nd k pos trivial
    have mono := MissingHunt.overflow_mono
      (show (induced es X).Sublist es from List.filter_sublist) X k
    have eq := balance hi hf nd pos fit
    omega
  · rw [show k = 0 by omega]
    exact Nat.zero_le _

theorem width_subset (nx : X.Nodup) (sub : X ⊆ V) (es : History) (i : Nat) :
    width V es i + X.length ≤ width X es i + V.length := by
  let p := fun x => reaches x i es
  have le := List.Nodup.length_le_of_subset (nx.filter (fun x => !p x))
    (show X.filter (fun x => !p x) ⊆ V.filter (fun x => !p x) from
      fun _ h => List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)
  have v : width V es i + (V.filter (fun x => !p x)).length = V.length := by
    simpa only [width,p,List.length_append] using (List.filter_append_perm p V).length_eq
  have x : width X es i + (X.filter (fun x => !p x)).length = X.length := by
    simpa only [width,p,List.length_append] using (List.filter_append_perm p X).length_eq
  omega

/-- Any proper selection of high rows must have many internal hidden
ordered pairs. Removing more vertices lowers the threshold one for one. -/
theorem high (hi : inside V es) (hf : fresh es)
    (mini : Minimum (fun _ _ => True) V es) (sub : X ⊆ V)
    (proper : X.length < V.length) (nd : X.Nodup) (fit : h ≤ V.length)
    (big : ∀ i ∈ X, h ≤ width V es i) :
    let k := h - (V.length - X.length)
    unitBound k k ≤ indirect es X := by
  intro k
  have le := group hi hf mini sub proper nd (k:=k) (by unfold k; omega)
  have zero : X.map (fun i => k - width X es i) = X.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hx
    have := big i hx
    have := width_subset nd sub es i
    unfold k
    omega
  simpa [shortage,zero,List.map_const',List.sum_replicate_nat] using le


/-- For a group S, each surviving row pays for missing S-labels up to
its original shortage. Hidden ordered pairs are counted on the ambient
history, so the difference between the two indirect terms counts exactly
the hidden pairs touching S. -/
theorem group_loss {S : List Nat}
    (nv : V.Nodup) (hi : inside V es) (hf : fresh es)
    (mini : Minimum (fun _ _ => True) V es) (part : (S++X).Perm V)
    (nonempty : S ≠ []) (pos : 0 < h) (fit : h ≤ V.length)
    (bad : unitBound V.length h + rowOverflow V es h < es.length) :
    unitBound (h-S.length) (h-S.length) + indirect es V +
      (S.map (fun i => h - width V es i)).sum +
      (X.map (fun i => min (h - width V es i) (S.length - width S es i))).sum <
      unitBound h h + indirect es X := by
  have all := balance hi hf nv pos fit
  have fixed : induced es V = es :=
    List.filter_eq_self.mpr fun e he => decide_eq_true ⟨(hi e he).1,(hi e he).2.1⟩
  rw [fixed] at all
  have len : S.length + X.length = V.length := by
    simpa only [List.length_append] using part.length_eq
  have xs : X ⊆ V := fun _ hx => part.subset (List.mem_append_right _ hx)
  have nx := (List.nodup_append.mp (part.symm.nodup nv)).2.1
  have ns := List.length_pos_iff.mpr nonempty
  have sub := group hi hf mini xs (by omega) nx (k:=h-S.length) (by omega)
  let q := fun i => h - width V es i
  let t := fun i => min (q i) (S.length - width S es i)
  have one (i : Nat) : q i = h - S.length - width X es i + t i := by
    have width_eq : width S es i + width X es i = width V es i := by
      simpa only [width,List.filter_append,List.length_append] using
        (part.filter (fun j => reaches j i es)).length_eq
    have := width_le S es i
    unfold t q
    omega
  have charge : shortage V es h = (S.map q).sum + (shortage X es (h-S.length) +
      (X.map t).sum) := by
    change (V.map q).sum = _
    rw [← (part.map q).sum_nat,List.map_append,List.sum_append,shortage,
      ← Grouped.sum_plus]
    congr 2
    exact List.map_congr_left (fun i _ => one i)
  change unitBound (h-S.length) (h-S.length) + indirect es V +
      (S.map q).sum + (X.map t).sum < _
  omega

end RA.Delete
