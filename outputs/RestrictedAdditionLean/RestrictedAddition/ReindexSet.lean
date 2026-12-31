import RestrictedAddition.AllocationBound
import RestrictedAddition.ClosedCount

namespace RA
open Grouped

private def to_indices (V : List Nat) (e : Edge) : Edge :=
  (V.idxOf e.1,V.idxOf e.2)

private theorem idx_inj {V : List Nat} {x y : Nat} (hx : x ∈ V) (hy : y ∈ V)
    (eq : V.idxOf x = V.idxOf y) : x = y := by
  have left : V[V.idxOf x]? = some x := by
    have h := List.idxOf_lt_length_of_mem hx
    rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
  have right : V[V.idxOf y]? = some y := by
    have h := List.idxOf_lt_length_of_mem hy
    rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
  rw [eq,right] at left
  exact (Option.some.inj left).symm

/-- Every path in the compressed history ending at the index of y
lifts to a path ending at y with the prescribed initial index. -/
private theorem lift_index_path {V : List Nat} {es : History} {i y : Nat}
    (hi : inside V es) (hy : y ∈ V)
    (h : path i (V.idxOf y) (es.map (to_indices V))) :
    ∃ x ∈ V, V.idxOf x = i ∧ path x y es := by
  induction es generalizing i with
  | nil => exact ⟨y,hy,h.symm,rfl⟩
  | cons e es ih =>
    have rest : inside V es := fun z hz => hi z (List.mem_cons_of_mem _ hz)
    obtain ⟨ha,hb,_⟩ := hi e List.mem_cons_self
    rcases h with hp | ⟨eq,hp⟩
    · obtain ⟨x,hx,hix,px⟩ := ih rest hp
      exact ⟨x,hx,hix,.inl px⟩
    · obtain ⟨x,hx,hix,px⟩ := ih rest hp
      have xb : x = e.2 := idx_inj hx hb hix
      exact ⟨e.1,ha,eq.symm,.inr ⟨rfl,xb ▸ px⟩⟩

/-- Apply the uniform set bound to an arbitrary duplicate-free list
of vertex labels by numbering its entries in their given order. -/
theorem uniform_on_list_at {V : List Nat} {es : History} {m : Nat}
    (u : ∀ g, inside (List.range V.length) g → fresh g → RowBound V.length m g →
      g.length ≤ unitBound V.length m) (hi : inside V es) (hf : fresh es)
    (hr : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m)
    (nd : V.Nodup) : (V.map (deg es)).sum ≤ unitBound V.length m := by
  let fs := es.map (to_indices V)
  have fi : inside (List.range V.length) fs := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,y,ne⟩ := hi f hf
    exact ⟨List.mem_range.mpr (List.idxOf_lt_length_of_mem x),
      List.mem_range.mpr (List.idxOf_lt_length_of_mem y),fun eq => ne (idx_inj x y eq)⟩
  have ff : fresh fs := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hf
    intro e f he hf old
    obtain ⟨a,b,_⟩ := hi e he
    obtain ⟨c,d,_⟩ := hi f hf
    exact ⟨fun eq => old.1 (Prod.ext (idx_inj a c (congrArg Prod.fst eq))
      (idx_inj b d (congrArg Prod.snd eq))),
      fun eq => old.2 (Prod.ext (idx_inj a d (congrArg Prod.fst eq))
      (idx_inj b c (congrArg Prod.snd eq)))⟩
  have fr : RowBound V.length m fs := by
    intro j hj
    have hy := List.getElem_mem (l:=V) hj
    obtain ⟨S,hc,hl⟩ := hr _ hy
    refine ⟨S.map (fun x => V.idxOf x),?_,by simpa using hl⟩
    intro i h
    have p : path i (V.idxOf V[j]) fs := by rw [nd.idxOf_getElem j hj]; exact h
    obtain ⟨x,_,ix,hx⟩ := lift_index_path hi hy p
    exact List.mem_map.mpr ⟨x,hc x hx,ix⟩
  rw [degree_sum_on nd hi]
  simpa [fs] using u fs fi ff fr

theorem uniform_on_list (u : UniformSet) {V : List Nat} {es : History} {m : Nat}
    (hm : 0 < m) (hi : inside V es) (hf : fresh es)
    (hr : ∀ i ∈ V, ∃ S : List Nat, (∀ x, path x i es → x ∈ S) ∧ S.length ≤ m)
    (nd : V.Nodup) : (V.map (deg es)).sum ≤ unitBound V.length m := by
  exact uniform_on_list_at (fun g => u _ _ g hm) hi hf hr nd

end RA
