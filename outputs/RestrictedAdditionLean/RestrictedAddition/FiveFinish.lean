import RestrictedAddition.FiveClassify
import RestrictedAddition.FiveAssemble
import RestrictedAddition.FiveCharge
import RestrictedAddition.FiveCapacity
import RestrictedAddition.FivePoint

namespace RA.Five
open Gate Grouped Pair
variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

theorem late_avoid (r : Residue es L a b c t ab bc ca)
    (f : Link es L c a ca) (alt : (a,b) ∈ es ∨ bc.length ≤ ab.length)
    (late : ab.length < ca.length) (no : ¬path b c ca) :
    (b,c) ∉ es ∧ NoSend L es b (Late es L c ca) := by
  obtain ⟨lab,_,lbc,lcb⟩ := Tour.loose_triple (D:=[]) r.setup (List.Perm.refl _)
  have g := r.tbc.link lbc r.second.rev
  by_cases pre : bc.length < ca.length
  · have ban : (b,c) ∉ es := fun edge => no (pathOfEdge (r.tbc.prior f.pre pre edge))
    have inc : bc ⊆ ca := by
      rcases List.prefix_or_prefix_of_prefix g.pre f.pre with h | h
      · exact h.subset
      · have := h.length_le
        omega
    obtain ⟨x,s,cut,hx⟩ := r.tbc
    obtain ⟨_,xl,_,last,_⟩ := hx.resolve_left fun e => ban (by rw [cut,e]; simp)
    exact ⟨ban,after_contact (I:=fun p => (p,c) ∉ ca) lcb cut xl
      (fun h => ban (r.onlyBC h)) last fun _ out h => out (inc h)⟩
  have abEdge := alt.resolve_right (by omega)
  have ban : (b,c) ∉ es := by
    intro edge
    have mem := r.tab.prior g.pre (by omega) abEdge
    obtain ⟨x,s,cut,hx⟩ := r.tbc
    have same := hx.resolve_right fun soft => soft.1 edge
    apply r.ac
    rw [cut,same]
    exact join_path (pathOfEdge mem) (pathOfEdge List.mem_cons_self)
  refine ⟨ban,?_⟩
  intro i hi ar bi
  obtain ⟨u,v,p,eq,_,out,j,hj,hR,bj⟩ :=
    area_cross_loose lcb (fun h => ban (r.onlyBC h)) hi ar bi
  obtain ⟨s,cut⟩ := f.pre
  have pc : (p,c) ∈ ca ++ s := by rw [cut,eq]; simp
  have post := later_suffix (show fresh (ca++s) from cut.symm ▸ r.setup.hf)
    (cut.trans eq) ((List.mem_append.mp pc).resolve_left out) bj
  have aj : a ≠ j := fun h => (List.nodup_cons.mp lab.nd).1
    (List.mem_cons_of_mem _ (h.symm ▸ hj))
  apply f.late r.ac j hj hR
  apply r.setup.hc a j hj aj
  rw [← cut]
  exact join_path (pathOfEdge (r.tab.prior f.pre late abEdge)) (pathOfEdge post)

theorem bound {late : Bool} {P Q U W R : Pred}
    (r : Residue es L a b c t ab bc ca) (h : Cert es L a b c late P Q U W R) :
    es.length ≤ unitBound (3+L.length) (t+1) := by
  have pay := gate_count (u:=ka late) (v:=2) (z:=kc late) r.setup (capacity r h) (point h)
  have sm := r.large
  have result := finish r.setup (by omega) (Nat.le_trans pay
    (Nat.add_le_add_right (charge r.setup h) 3))
  rw [degree_sum_on r.setup.nd r.setup.hi] at result
  exact result

theorem other_orders : OtherOrders := by
  intro es L a b c t ab bc ca r alt
  obtain ⟨lab,lac,_,_⟩ := Tour.loose_triple (D:=[]) r.setup (List.Perm.refl _)
  have lca : Loose es L c a :=
    ⟨lac.hi,lac.hf,(List.Perm.swap _ _ _).nodup lac.nd,lac.ho,lac.hc⟩
  have e := r.tab.link lab r.first.rev
  have f := r.tca.link lca r.third.rev
  rcases classify r e f with send | ⟨lt,no,send⟩
  · obtain ⟨_,_,_,_,_,h⟩ := assemble (late:=false) r e f send (by simp) (by simp)
    exact bound r h
  · obtain ⟨ban,avoid⟩ := late_avoid r f alt lt no
    obtain ⟨_,_,_,_,_,h⟩ := assemble (late:=true) r e f send (fun _ => avoid) (fun _ => ban)
    exact bound r h

end RA.Five

namespace RA
open Gate

theorem three_iff_early_missing : ThreeBound ↔ EarlyMissing :=
  ⟨fun h => (three_iff_orders.mp h).1, fun h => three_iff_orders.mpr ⟨h,Five.other_orders⟩⟩

theorem uniform_three_of_early (early : EarlyMissing) {n m : Nat} {es : History}
    (hm : 0 < m) (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es)
    (few : ∀ D B, CriticalBlock n m es D B → (exceptions n (Pair.induced es B)).length ≤ 3) :
    es.length ≤ unitBound n m :=
  uniform_three_of_orders early Five.other_orders hm hi hf hr few

end RA
