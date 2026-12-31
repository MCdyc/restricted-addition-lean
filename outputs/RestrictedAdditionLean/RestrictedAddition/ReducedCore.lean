import RestrictedAddition.SparseRows
import RestrictedAddition.OneWayCut
import RestrictedAddition.MissingEdit

namespace RA
open Grouped

/-- Keep an operation only when its target does not reach its source in time. -/
def forwardOnly (g : History) := g.filter (fun e => !reaches e.2 e.1 g)

variable {V : List Nat} {g : History} {h : Nat}

theorem forward_strong
    (cuts : ∀ X : List Nat, X ⊆ V → X ≠ [] → (∃ y ∈ V, y ∉ X) →
      ∃ x ∈ X, ∃ y ∈ V, y ∉ X ∧ (x,y) ∈ g ∧ ¬path y x g) :
    ∀ x ∈ V, ∀ y ∈ V, SameComponent (forwardOnly g) x y := by
  classical
  have step (x : Nat) (hx : x ∈ V) (y : Nat) (hy : y ∈ V) : Back (forwardOnly g) y x := by
    let X := V.filter fun i => decide (Back (forwardOnly g) i x)
    have mem (i : Nat) : i ∈ X ↔ i ∈ V ∧ Back (forwardOnly g) i x := by simp [X]
    have xx := (mem x).mpr ⟨hx,.here⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ha,b,hb,out,e,miss⟩ := cuts X (fun _ hi => ((mem _).mp hi).1)
      (fun eq => by simp [eq] at xx) ⟨y,hy,fun he => no ((mem y).mp he).2⟩
    have edge : (a,b) ∈ forwardOnly g := by
      apply List.mem_filter.mpr
      exact ⟨e,by simp [← Bool.not_eq_true,reaches_spec,miss]⟩
    exact out ((mem b).mpr ⟨hb,(Back.prev edge Back.here).trans ((mem a).mp ha).2⟩)
  exact fun x hx y hy => ⟨step x hx y hy,step y hy x hx⟩

/-- All restrictions hold simultaneously and none presupposes results
about smaller instances. -/
structure ReducedCore (n : Nat) (V : List Nat) (g : History) (h : Nat)
    : Prop extends StrongCore n V g h where
  oneWay : ∀ x ∈ V, ∀ y ∈ V, SameComponent (forwardOnly g) x y
  cuts : ∀ X Y : List Nat, (Y++X).Perm V → X ≠ [] → Y ≠ [] →
    (Pair.induced g X).length + (Pair.induced g Y).length + (X.map (width Y g)).sum < g.length
  sparse : SparseRows g (exceptions n g) 0
  robust : ∀ f : History, f.Sublist g → g.length = f.length+1 →
    rowOverflow V f h = rowOverflow V g h ∧
    ∀ i ∈ V, h < width V g i → ∀ x ∈ V, path x i g → path x i f

theorem least_of_example (P : Nat → Prop) (ex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, b < a → ¬P b := by
  obtain ⟨a,h⟩ := ex
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases yes : ∃ b, b < a ∧ P b
    · obtain ⟨b,lt,hb⟩ := yes
      exact ih b lt hb
    · exact ⟨a,h,fun b lt hb => yes ⟨b,lt,hb⟩⟩

private def Fails (V : List Nat) (g : History) (h : Nat) :=
  V.Nodup ∧ inside V g ∧ fresh g ∧ 0 < h ∧
  unitBound V.length h + rowOverflow V g h < g.length

private theorem minimal_fails (ex : ∃ V g h, Fails V g h) :
    ∃ V g h, Fails V g h ∧
      (∀ (W : List Nat) f k, W.length < V.length → ¬ Fails W f k) ∧
      (∀ (f : History) k, f.length < g.length → ¬ Fails V f k) := by
  obtain ⟨V,g,h,b⟩ := ex
  obtain ⟨a,⟨X,e,t,rfl,w⟩,lt⟩ := least_of_example
    (fun a => ∃ X : List Nat, ∃ e t, X.length = a ∧ Fails X e t) ⟨_,V,g,h,rfl,b⟩
  obtain ⟨b,⟨f,k,rfl,z⟩,sm⟩ := least_of_example
    (fun b => ∃ f : History, ∃ k, f.length = b ∧ Fails X f k) ⟨_,e,t,rfl,w⟩
  exact ⟨X,f,k,z,fun W u j l p => lt _ l ⟨W,u,j,rfl,p⟩,
    fun u j l p => sm _ l ⟨u,j,rfl,p⟩⟩

private theorem labels_bounded (V : List Nat) : ∃ n, V ⊆ List.range n := by
  refine ⟨V.sum+1,?_⟩
  intro x hx
  apply List.mem_range.mpr
  induction V with
  | nil => contradiction
  | cons a T ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := ih hm
      omega

theorem reduced_witness (nd : V.Nodup) (hi : inside V g) (hf : fresh g) (pos : 0 < h)
    (bad : unitBound V.length h + rowOverflow V g h < g.length) :
    ∃ n B es j, ReducedCore n B es j ∧
      es.length = unitBound B.length j + rowOverflow B es j + 1 := by
  obtain ⟨B,es,t,⟨dn,ins,fr,pt,b⟩,short,less⟩ :=
    minimal_fails ⟨V,g,h,nd,hi,hf,pos,bad⟩
  have far : t+3 ≤ B.length := Nat.le_of_not_lt fun le =>
    Nat.not_le_of_lt b (overflow_two dn ins fr pt (by omega))
  obtain ⟨j,pj,big,v,below,above⟩ := best_threshold pt (by omega) b dn ins fr
  have gap : j+3 ≤ B.length := Nat.le_of_not_lt fun le =>
    Nat.not_le_of_lt v (overflow_two dn ins fr pj (by omega))
  have minimal (W : List Nat) (f : History) (k : Nat) (lt : W.length < B.length)
      (wn : W.Nodup) (i : inside W f) (fresh' : fresh f) (kp : 0 < k) :
      f.length ≤ unitBound W.length k + rowOverflow W f k :=
    Nat.le_of_not_lt fun wrong => short W f k lt ⟨wn,i,fresh',kp,wrong⟩
  have fw := forward_strong (fun _ => one_way_cut dn ins fr pj v minimal)
  have lift {x y : Nat} (e : Back (forwardOnly es) x y) : Back es x y := by
    induction e with
    | here => exact .here
    | prev a _ ih => exact .prev (List.mem_filter.mp a).1 ih
  obtain ⟨n,sub⟩ := labels_bounded B
  obtain ⟨L,p,hc⟩ := split_exceptions dn sub ins
  have sparse := sparse_of_overflow (k:=0) dn ins fr pj p hc v
  have many := sparse.four
  have few : (exceptions n es).length < unitBound j j := by
    have := overflow_exception_cap dn sub ins fr pj
    have := unitBound_identity (Nat.le_of_lt big)
    omega
  have large : 4 ≤ j := by
    apply Nat.le_of_not_lt
    intro small
    have bound := tri_le_tri (a:=j) (b:=3) (by omega)
    rw [show unitBound 3 3 = 3 by decide] at bound
    omega
  have ok (f : History) (sl : f.Sublist es) (len : es.length = f.length+1) :
      f.length ≤ unitBound B.length j + rowOverflow B f j :=
    Nat.le_of_not_lt fun wrong => less f j (by omega)
      ⟨dn,fun e he => ins e (sl.subset he),fr.sublist sl,pj,wrong⟩
  refine ⟨n,B,es,j,⟨⟨dn,sub,ins,fr,?_,large,gap,below,above,by omega,few,by intros; omega⟩,
    fw,fun _ _ => strict_cut dn ins fr pj v minimal,sparse,?_⟩,?_⟩
  · intro x hx y hy
    have h := fw x hx y hy
    exact ⟨lift h.1,lift h.2⟩
  · intro f sl len
    exact ⟨(MissingHunt.predecessor_tight sl len (ok f sl len) v).2.1.symm,
      fun _ i b _ x => MissingHunt.predecessor_labels sl len (ok f sl len) v i b x⟩
  · obtain ⟨f,sl,len⟩ : ∃ f : History, f.Sublist es ∧ es.length = f.length + 1 := by
      cases es with
      | nil => simp at v
      | cons e es => exact ⟨es,List.sublist_cons_self _ _,rfl⟩
    exact (MissingHunt.predecessor_tight sl len (ok f sl len) v).2.2

/-- There is no assumption about smaller instances in this remaining problem. -/
def RemainingReduced : Prop := ∀ n B g h, ReducedCore n B g h →
  g.length ≠ unitBound B.length h + rowOverflow B g h + 1

theorem uniform_iff_reduced : UniformSet ↔ RemainingReduced := by
  constructor
  · intro u n B es j c eq
    have := overflow_of_uniform u c.nd c.hi c.hf (Nat.lt_of_lt_of_le (by decide) c.large)
    omega
  · intro r
    apply uniform_iff_remaining_four.mpr
    intro n B es j c _
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨k,T,f,l,a,e⟩ := reduced_witness c.nd c.hi c.hf
      (Nat.lt_of_lt_of_le (by decide) c.large) bad
    exact r k T f l a e

theorem positive_of_reduced (r : RemainingReduced) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_reduced.mpr r)

end RA
