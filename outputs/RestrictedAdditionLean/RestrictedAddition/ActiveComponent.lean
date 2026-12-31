import RestrictedAddition.JointCut

namespace RA.Realize.CoreCut
open Grouped Pair

variable {es : History} {R L A B X Y : List Nat} {t δ i x : Nat}

/-- The internal vertices of this static walk must be ordinary and have
strictly positive spare capacity relative to A. -/
inductive Feeds (es : History) (L A : List Nat) (t : Nat) : Nat → Prop where
  | last {x y} : y ∈ A → (x,y) ∈ es → Feeds es L A t x
  | step {x y} : y ∈ L → 0 < spare es A t y → (x,y) ∈ es →
      Feeds es L A t y → Feeds es L A t x

private theorem zero_map {f : Nat → Nat} (all : ∀ x ∈ X, f x = 0) :
    (X.map f).sum = 0 := by
  rw [show X.map f = X.map (fun _ => 0) from List.map_congr_left all]
  simp [List.map_const',List.sum_replicate_nat]

private theorem no_send (all : ∀ x ∈ X, (x,i) ∉ es) : sends es X i = 0 := by
  unfold sends
  rw [List.filter_eq_nil_iff.mpr (by
    intro x hx
    exact fun h => all _ hx (of_decide_eq_true h))]
  rfl

theorem feed_cut (c : CoreCut es L R t δ) (p : (A++B).Perm R)
    (left : A ≠ []) (right : B ≠ []) : ∃ b ∈ B, Feeds es L A t b := by
  classical
  apply Classical.byContradiction
  intro no
  let F := fun i => decide (Feeds es L A t i)
  let Y := L.filter F
  let X := L.filter (fun i => !(F i))
  have q : (X++Y).Perm L := List.perm_append_comm.trans (List.filter_append_perm F L)
  have blocked (i) (hi : i ∈ B++X) (f : Feeds es L A t i) : False := by
    rcases List.mem_append.mp hi with hb | hx
    · exact no ⟨i,hb,f⟩
    have k := (List.mem_filter.mp hx).2
    simp [F,f] at k
  have a : (A.map (sends es (B++X))).sum = 0 := by
    apply zero_map
    exact fun i hi => no_send (fun z hz e => blocked z hz (.last hi e))
  have y : (Y.map (fun i => min (sends es (B++X) i) (spare es A t i))).sum = 0 := by
    apply zero_map
    intro i hi
    obtain ⟨il,fi⟩ := List.mem_filter.mp hi
    have f : Feeds es L A t i := of_decide_eq_true fi
    by_cases pos : 0 < spare es A t i
    · have eq : sends es (B++X) i = 0 :=
        no_send (fun z hz e => blocked z hz (.step il pos e f))
      omega
    omega
  have := c.joint_cut p q left right
  have := c.pos
  omega

def active (es : History) (L R : List Nat) (t : Nat) :=
  L.filter (fun i => decide (t < ordinary es L i + R.length ∧ sends es R i < R.length))

def backbone (es : History) (L R : List Nat) (t : Nat) :=
  induced es (R++active es L R t)

theorem active_of_spare (c : CoreCut es L R t δ) (p : (A++B).Perm R)
    (il : i ∈ L) (f : 0 < spare es A t i) : i ∈ active es L R t := by
  have eq : sends es R i = sends es A i + sends es B i := by
    unfold sends
    rw [← (p.filter _).length_eq,List.filter_append,List.length_append]
  have le : sends es B i ≤ B.length := List.length_filter_le _ _
  have e := degree_parts c.setup i
  have len := p.length_eq
  rw [List.length_append] at len
  unfold spare room at f
  exact List.mem_filter.mpr ⟨il,decide_eq_true (by constructor <;> omega)⟩

theorem feed_path (c : CoreCut es L R t δ) (p : (A++B).Perm R)
    (f : Feeds es L A t x) (hx : x ∈ R++active es L R t) :
    ∃ a ∈ A, Back (backbone es L R t) a x := by
  induction f with
  | @last u a ha e =>
    have am := List.mem_append_left (active es L R t) (p.subset (List.mem_append_left _ ha))
    exact ⟨a,ha,.prev (List.mem_filter.mpr ⟨e,decide_eq_true ⟨hx,am⟩⟩) .here⟩
  | @step u v hv sp e _ ih =>
    have vm := List.mem_append_right R (c.active_of_spare p hv sp)
    obtain ⟨a,ha,path⟩ := ih vm
    exact ⟨a,ha,.prev (List.mem_filter.mpr ⟨e,decide_eq_true ⟨hx,vm⟩⟩) path⟩

theorem restricted_path (c : CoreCut es L R t δ) {y : Nat} (hx : x ∈ R) (hy : y ∈ R) :
    Back (backbone es L R t) y x := by
  classical
  apply Classical.byContradiction
  intro no
  let P := fun u => decide (Back (backbone es L R t) y u)
  have pa := List.filter_append_perm P R
  have l : y ∈ R.filter P := List.mem_filter.mpr ⟨hy,decide_eq_true Back.here⟩
  have r : x ∈ R.filter (fun u => !(P u)) := List.mem_filter.mpr ⟨hx,by simp [P,no]⟩
  obtain ⟨b,hb,f⟩ := c.feed_cut pa (List.ne_nil_of_mem l) (List.ne_nil_of_mem r)
  obtain ⟨br,blocked⟩ := List.mem_filter.mp hb
  obtain ⟨a,ha,path⟩ := c.feed_path pa f (List.mem_append_left _ br)
  have reached : Back (backbone es L R t) y a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hit := reached.trans path
  simp [P,hit] at blocked

theorem active_strong (c : CoreCut es L R t δ) :
    ∀ x ∈ R, ∀ y ∈ R, SameComponent (backbone es L R t) x y :=
  fun _ hx _ hy => ⟨c.restricted_path hx hy,c.restricted_path hy hx⟩

end RA.Realize.CoreCut
