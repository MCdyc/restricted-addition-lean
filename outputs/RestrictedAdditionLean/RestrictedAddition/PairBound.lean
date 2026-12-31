import RestrictedAddition.PairOrient
import RestrictedAddition.PairBudget
import RestrictedAddition.PairCharge
import RestrictedAddition.PairOffset
import RestrictedAddition.PairProject
import RestrictedAddition.PairShift

namespace RA.Pair

variable {es : History} {L : List Nat} {a b r t : Nat}

/-- The earlier blocks contribute d i incoming operations at i.  Their
labels are disjoint from all labels in the present block. -/
private theorem ready_bound (base : Base es L a b) (h : Ready es L a b)
    (ht : 1 ≤ t) (d : Nat → Nat) (hd : ∀ i ∈ a::b::L, d i ≤ r)
    (cap : ∀ i ∈ a::b::L, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧
      S.length + d i ≤ t + r + 1) :
    (senders a es).length + (senders b es).length + d a + d b +
      (L.map (fun i => min (senders i es).length t)).sum ≤
      unitBound (L.length+2) (t+1) + r + r := by
  obtain ⟨P,Q,U,E,D,k,c,hk,zero,one,_,_⟩ := h
  obtain ⟨ha,hb,eq⟩ := pair_budget_offset base c.rev hk (fun e => (one e).1) d cap
  have balance := pair_offset c k ha hb (hd a (by simp)) (hd b (by simp))
  have miss : NoSend L es a (Z P Q U) := by
    rintro i hi (hq | ⟨hp,_⟩)
    · exact c.avoidQ i hi hq
    · exact c.avoidP i hi hp
  have second : k = 0 → NoSend L es b (Z P Q U) := by
    rintro h i hi (hq | ⟨_,hu⟩)
    · exact zero h i hi hq
    · exact c.avoidU i hi hu
  have slots := pair_charge_clip base ht (Y P U) (Z P Q U) k hk
    (fun i hi x => Or.imp (c.avoidP i hi) (c.avoidU i hi) x) miss second
    (fun i hi y z => ⟨miss i hi z,by
      by_cases g : k = 0
      · exact second g i hi z
      · exact c.avoidU i hi (Or.resolve_left y ((one (by omega)).2 i))⟩)
  omega

theorem pair_bound (base : Base es L a b) (ht : 1 ≤ t)
    (d : Nat → Nat) (hd : ∀ i ∈ a::b::L, d i ≤ r)
    (cap : ∀ i ∈ a::b::L, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧
      S.length + d i ≤ t + r + 1) :
    (senders a es).length + (senders b es).length + d a + d b +
      (L.map (fun i => min (senders i es).length t)).sum ≤
      unitBound (L.length+2) (t+1) + r + r := by
  rcases orient base with h | h
  · exact ready_bound base h ht d hd cap
  · have p : (b::a::L).Perm (a::b::L) := List.Perm.swap _ _ _
    have := ready_bound base.swap h ht d (r := r)
      (fun i hi => hd i (p.subset hi)) (fun i hi => cap i (p.subset hi))
    omega

private theorem sum_extra {f g : Nat → Nat} (h : ∀ i ∈ L, f i ≤ g i + r) :
    (L.map f).sum ≤ (L.map g).sum + L.length * r := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have head := h i List.mem_cons_self
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega


/-- Append one nontrivial component. Only the induced history is tested for
exceptional rows. The incoming edges from earlier components are retained
in the final count. -/
theorem append_pair {n m : Nat} {R B W : List Nat}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (hd : (R++B).Nodup) (sub : B ⊆ List.range n)
    (closed : ∀ x y, (x,y) ∈ es → y ∈ B → x ∈ R ++ B)
    (p : (a::b::W).Perm B) (hc : CleanRows (induced es B) W)
    (prev : (R.map (fun i => (senders i es).length)).sum ≤ unitBound R.length m) :
    ((R++B).map (fun i => (senders i es).length)).sum ≤ unitBound (R++B).length m := by
  obtain ⟨d,ds,eq,cap,deg⟩ := project_block hi hf hr hd sub closed
  rw [List.map_append,List.sum_append,List.length_append]
  by_cases sat : m-1 ≤ R.length
  · have s := sum_extra (f:=fun i => (senders i es).length) (g:=fun _ => 0)
      (r:=m-1) (L:=B) (by simpa using deg)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.zero_add] at s
    have z := saturated B.length sat
    rw [Nat.sub_add_cancel hm] at z
    omega
  let f := induced es B
  have sl : f.Sublist es := List.filter_sublist
  have fi : inside B f := by
    intro e he
    have g : e.1 ∈ B ∧ e.2 ∈ B := of_decide_eq_true (List.mem_filter.mp he).2
    exact ⟨g.1,g.2,(hi _ (sl.subset he)).2.2⟩
  have ff : fresh f := List.Pairwise.sublist sl hf
  have nd := (List.nodup_append.mp hd).2.1
  have dw := (List.nodup_cons.mp (List.nodup_cons.mp (p.symm.nodup nd)).2).2
  obtain ⟨T,pt,ho⟩ := direct_order fi ff (W:=W) (fun x y _ hy => hc x y hy) dw
  have pm := ((pt.cons b).cons a).trans p
  have base : Base f T a b := by
    refine ⟨?_,ff,pm.symm.nodup nd,ho,fun x y h => hc x y (pt.subset h)⟩
    intro e he
    obtain ⟨x,y,ne⟩ := fi _ he
    exact ⟨pm.symm.subset x,pm.symm.subset y,ne⟩
  let t := m-1-R.length
  have tm : t + R.length + 1 = m := by unfold t; omega
  have ht : 1 ≤ t := by unfold t; omega
  have main := pair_bound base ht d (r:=R.length)
    (fun i h => ds i (pm.subset h)) (by rw [tm]; exact fun i h => cap i (pm.subset h))
  have reg := sum_extra (L:=T) (r:=R.length) (f:=fun i => (senders i es).length)
      (g:=fun i => min (senders i f).length t) (by
    intro i h
    have im := pm.subset (List.mem_cons_of_mem a (List.mem_cons_of_mem b h))
    have sz := ds i im
    have up := deg i im
    have same : (senders i es).length = (senders i f).length + d i := eq i im
    omega)
  have ua : a ∈ B := pm.subset (by simp)
  have ub : b ∈ B := pm.subset (by simp)
  have s := shifted (r:=R.length) (t:=t) B.length
  rw [show R.length+t+1=m by omega,← pm.length_eq,List.length_cons,List.length_cons,
    Nat.succ_mul,Nat.succ_mul] at s
  rw [← (pm.map (fun i => (senders i es).length)).sum_nat, List.map_cons,List.sum_cons,
    List.map_cons,List.sum_cons,eq a ua,eq b ub,← pm.length_eq,List.length_cons,List.length_cons]
  rw [show T.length + 2 = T.length + 1 + 1 from rfl] at main
  change _ + ((senders a f).length + _ + ((senders b f).length + _ + _)) ≤ _
  omega

end RA.Pair
