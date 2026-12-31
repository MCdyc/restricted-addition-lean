import RestrictedAddition.TriSplit

namespace RA.Tri
open Pair Grouped
variable {es : History} {L R D : List Nat} {a b c t : Nat}

/-- Two successive calls on three exceptional rows transmit a new label
when the shortcut was never used. -/
def Via (es : History) (a b c : Nat) : Prop :=
  (a,c) ∉ es ∧ ∃ l s : History, es = l ++ (a,b)::s ∧ (b,c) ∈ s

theorem Via.edges (h : Via es a b c) :
    (a,b) ∈ es ∧ (b,c) ∈ es ∧ path a c es := by
  obtain ⟨_,l,s,eq,bc⟩ := h
  rw [eq]
  refine ⟨by simp, by simp [bc],?_⟩
  apply pathMono (List.sublist_append_right _ _)
  exact .inr ⟨rfl,pathOfEdge bc⟩

/-- The suffix of the path may pass through any number of ordinary rows. -/
def Flow (es : History) (a b c : Nat) : Prop :=
  a ≠ c ∧ b ≠ c ∧ (a,c) ∉ es ∧ ∃ l s : History, es = l ++ (a,b)::s ∧ path b c s

theorem Flow.edges (h : Flow es a b c) : (a,b) ∈ es ∧ path a c es := by
  obtain ⟨_,_,_,l,s,eq,bc⟩ := h
  rw [eq]
  refine ⟨by simp,?_⟩
  apply pathMono (List.sublist_append_right _ _)
  exact .inr ⟨rfl,bc⟩

theorem flow_cut (w : Setup es L R t) (pm : (D++[a,b,c]).Perm R)
    (tr : Flow es a b c) (direct : (b,c) ∈ es) (nba : ¬path b a es) (ncb : ¬path c b es) :
    ∃ P Q U V W, RA.Tri.Cut es L a b c P Q U V W := by
  have nd : (a::b::c::L).Nodup :=
    ((List.sublist_append_right D [a,b,c]).append_right L).nodup
      ((pm.append_right L).symm.nodup w.nd)
  have ndab : (a::b::L).Nodup :=
    ((List.sublist_cons_self c L).cons_cons b |>.cons_cons a).nodup nd
  have ndbc := (List.nodup_cons.mp nd).2
  have ndcb : (c::b::L).Nodup := (List.Perm.swap c b L).nodup ndbc
  have ab : Loose es L a b := ⟨fun e he => (w.hi _ he).2.2,w.hf,ndab,w.ho,w.hc⟩
  have bc : Loose es L b c := ⟨ab.hi,w.hf,ndbc,w.ho,w.hc⟩
  have cb : Loose es L c b := ⟨ab.hi,w.hf,ndcb,w.ho,w.hc⟩
  obtain ⟨_,_,_,l,s,eq,edge⟩ := tr
  obtain ⟨P,Q,first⟩ := split_at (T:=fun i => Knows es a i ∧ Knows es b i ∧ Knows es c i)
    ab nba eq (by
      intro i _ ip
      unfold Knows
      rw [eq]
      exact ⟨join_path ip (pathRefl _ _),join_path ip (pathOfEdge List.mem_cons_self),
        join_path ip (.inr ⟨rfl,edge⟩)⟩)
  obtain ⟨l',s',eq'⟩ := List.append_of_mem direct
  obtain ⟨U,V,second⟩ := split_at (T:=fun i => Knows es b i ∧ Knows es c i) bc ncb eq' (by
    intro i _ ip
    unfold Knows
    rw [eq']
    exact ⟨join_path ip (pathRefl _ _),join_path ip (pathOfEdge List.mem_cons_self)⟩)
  refine ⟨P,Q,U,V,Area es L c (fun _ => True),first,second,
    fun i hi e => ⟨area_parents hi trivial e,pathOfEdge e⟩,?_,area_nosend_loose cb _⟩
  intro i hi ext
  obtain ⟨u,v,p,e,_,_,ip⟩ := area_ext_loose cb hi ext
  unfold Knows
  rw [e]
  exact join_path (pathOfEdge ip) (pathOfEdge List.mem_cons_self)

end RA.Tri
