import RestrictedAddition.MinEdge
import RestrictedAddition.PeakSelect
import RestrictedAddition.SparseCore
import RestrictedAddition.ElasticCut

namespace RA
open Grouped Pair

/-- Minimize the number of vertices, then the number of operations, then
    the threshold among all violations on the chosen vertex set. -/
structure Short (n : Nat) (V : List Nat) (es : History) (h : Nat)
    : Prop extends SparseCore n V es h where
  smaller : Smaller V
  exactLoss : es.length = unitBound V.length h + rowOverflow V es h + 1
  shorter : ∀ (f : History) (k : Nat), f.length < es.length → inside V f → fresh f → 0 < k →
    f.length ≤ unitBound V.length k + rowOverflow V f k
  first : ∀ k, 0 < k → k < h → es.length ≤ unitBound V.length k + rowOverflow V es k
  best : ∀ k, 0 < k → es.length ≤ unitBound V.length k + rowOverflow V es k + 1
  edgeMin : MinCount.EdgeMinimum V es
  minimal : Quad.Minimum (fun _ _ => True) V es
  elasticCuts : ElasticCuts V es h
  elastic : Elastic V es h
  gaps : V.length-2 ≤ (h-1)*(low V es h - h) ∧
    V.length-2 ≤ (V.length-h)*(h-1-low V es (h-1))
  five : h+2 ≤ low V es h ∧ low V es (h-1)+3 ≤ h ∧
    5 ≤ (V.filter (fun i => decide (width V es i = h))).length ∧
    ((V.filter (fun i => decide (width V es i = h))).length = 5 →
      2*h ≤ V.length+2 ∧ V.length ≤ 2*h)
  budget : indirect es V + MinCount.deficit V es h + 1 = unitBound h h

variable {n : Nat} {V : List Nat} {es : History} {h : Nat}

theorem Short.pos (u : Short n V es h) : 0 < h :=
  Nat.lt_of_lt_of_le (by decide) u.large

theorem Short.bad (u : Short n V es h) :
    unitBound V.length h + rowOverflow V es h < es.length := by
  have := u.exactLoss
  omega

theorem Short.loss (u : Short n V es h) : Loss V es h :=
  ⟨u.nd,u.hi,u.hf,u.pos,u.bad⟩

theorem Short.edgeLoss (u : Short n V es h) {f : History}
    (sub : f.Sublist es) (less : f.length < es.length) :
    rowOverflow V es h - rowOverflow V f h ≤ es.length - f.length - 1 ∧
    rowOverflow V es h - rowOverflow V f h +
      (MinCount.dropped V es f h).length + low V es (h-1) ≤
        es.length - f.length - 1 + (h-1) :=
  MinCount.loss_budget u.edgeMin (Nat.lt_of_lt_of_le (by decide) u.large)
    (by have := u.far; omega) u.bad sub less

theorem Short.incident (u : Short n V es h) (x : Nat) (hx : x ∈ V) :
    h + (induced es (V.erase x)).length + (width V es x - h) +
      ((V.erase x).filter (fun i => decide (h < width V es i) && reaches x i es)).length
        ≤ es.length ∧
    1 + (induced es (V.erase x)).length + (width V es x - h) +
      ((V.erase x).filter (fun i => decide (width V es i < h) || reaches x i es)).length
        ≤ es.length := by
  have mini := fun X sx lt nx k kp => u.minimal X sx lt nx k kp trivial
  exact ⟨Quad.incident_high u.nd u.hi u.pos u.far u.bad mini x hx,
    Quad.incident_drop u.nd u.hi (Nat.lt_of_lt_of_le (by decide) u.large) u.bad mini x hx⟩

theorem short_at (u : Loss V es h) (sm : Smaller V) :
    ∃ n f j, Short n V f j := by
  obtain ⟨_,⟨g,k,rfl,z⟩,least⟩ := least_of_example
    (fun q => ∃ (g : History) (k : Nat), g.length = q ∧ Loss V g k) ⟨_,es,h,rfl,u⟩
  obtain ⟨j,⟨dn,ins,fr,pj,v⟩,first⟩ := least_of_example (fun j => Loss V g j) ⟨_,z⟩
  have shorter (f : History) (k : Nat) (lt : f.length < g.length)
      (i : inside V f) (fresh' : fresh f) (kp : 0 < k) :
      f.length ≤ unitBound V.length k + rowOverflow V f k :=
    Nat.le_of_not_lt fun bad => least _ lt ⟨_,_,rfl,dn,i,fresh',kp,bad⟩
  have edge : MinCount.EdgeMinimum V g :=
    fun f sl lt k kp => shorter f k lt (fun e he => ins _ (sl.subset he)) (fr.sublist sl) kp
  have mini : Quad.Minimum (fun _ _ => True) V g :=
    fun X _ lt nx k pos _ =>
      sm X _ k lt nx (Quad.inside_induced ins X) (fr.sublist List.filter_sublist) pos
  have gap : j+3 ≤ V.length := Nat.le_of_not_lt fun le =>
    Nat.not_le_of_lt v (overflow_two dn ins fr pj (by omega))
  have fw := forward_strong (fun _ => one_way_cut dn ins fr pj v sm)
  have lift {x y : Nat} (e : Back (forwardOnly g) x y) : Back g x y := by
    induction e with
    | here => exact .here
    | prev a _ ih => exact .prev (List.mem_filter.mp a).1 ih
  let m := V.sum + 1
  have sub : V ⊆ List.range m := Quad.labels V
  obtain ⟨L,p,hc⟩ := split_exceptions dn sub ins
  have sparse := sparse_of_overflow (k:=0) dn ins fr pj p hc v
  have many := sparse.four
  have few : (exceptions m g).length < unitBound j j := by
    have := overflow_exception_cap dn sub ins fr pj
    have := unitBound_identity (show j ≤ V.length by omega)
    omega
  have large : 4 ≤ j := by
    apply Nat.le_of_not_lt
    intro small
    have bound := tri_le_tri (a:=j) (b:=3) (by omega)
    rw [show unitBound 3 3 = 3 by decide] at bound
    omega
  have five := MinCount.five_rows dn ins large gap mini v
  have red : ReducedCore m V g j := by
    refine ⟨⟨dn,sub,ins,fr,?_,large,gap,by omega,by omega,by omega,few,by intros; omega⟩,
      fw,fun _ _ => strict_cut dn ins fr pj v sm,sparse,?_⟩
    · intro x hx y hy
      have b := fw x hx y hy
      exact ⟨lift b.1,lift b.2⟩
    · intro f sl len
      have ok := edge f sl (by omega) j pj
      exact ⟨(MissingHunt.predecessor_tight sl len ok v).2.1.symm,
        fun _ i b _ x => MissingHunt.predecessor_labels sl len ok v i b x⟩
  obtain ⟨f,sl,len⟩ : ∃ f : History, f.Sublist g ∧ g.length = f.length + 1 := by
    cases g with
    | nil => simp at v
    | cons e g => exact ⟨g,List.sublist_cons_self _ _,rfl⟩
  have eq := (MissingHunt.predecessor_tight sl len (edge f sl (by omega) j pj) v).2.2
  have cuts := elasticCuts dn ins fr pj v sm
  refine ⟨m,g,j,((red.toQuadCore v).toSparseCore v),sm,eq,shorter,?_,?_,edge,mini,cuts,
    cuts.strong dn ins fr,MinCount.gaps dn ins large gap mini v,five,?_⟩
  · exact fun i ip lt => Nat.le_of_not_lt fun bad => first _ lt ⟨dn,ins,fr,ip,bad⟩
  · intro i ip
    have := edge f sl (by omega) i ip
    have := MissingHunt.overflow_mono sl V i
    omega
  · have := MinCount.budget dn ins fr pj (by omega)
    omega

theorem short_witness_le (u : Loss V es h) :
    ∃ n W f j, W.length ≤ V.length ∧ Short n W f j := by
  obtain ⟨W,g,k,le,x,sm⟩ := smallest_loss u
  obtain ⟨n,f,j,s⟩ := short_at x sm
  exact ⟨n,W,f,j,le,s⟩

theorem short_witness (u : Loss V es h) : ∃ n W f j, Short n W f j := by
  obtain ⟨n,W,f,j,_,s⟩ := short_witness_le u
  exact ⟨n,W,f,j,s⟩

def NoShort : Prop := ∀ n V es h, ¬Short n V es h

theorem uniform_iff_no_short : UniformSet ↔ NoShort := by
  rw [uniform_iff_sparse_core]
  constructor
  · exact fun rem n V es h c => rem n V es h c.toSparseCore c.exactLoss
  · intro rem n V es h c eq
    obtain ⟨m,W,f,j,s⟩ := short_witness
      (show Loss V es h from ⟨c.nd,c.hi,c.hf,Nat.lt_of_lt_of_le (by decide) c.large,by omega⟩)
    exact rem m W f j s

theorem positive_of_no_short (r : NoShort) : PositiveGreedy :=
  positive_of_uniform (uniform_iff_no_short.mpr r)

theorem input_short {n K : Nat} {a : State} {g : History}
    (hl : Legal (List.range n) K a g) (bad : (unsortedPlan n K a).length < g.length) :
    ∃ m W f j, Short m W f j := by
  obtain ⟨_,V,es,h,c,eq⟩ := input_sparse_core hl bad
  exact short_witness
    (show Loss V es h from ⟨c.nd,c.hi,c.hf,Nat.lt_of_lt_of_le (by decide) c.large,by omega⟩)

end RA
