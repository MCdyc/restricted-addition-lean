import RestrictedAddition.Covered

namespace RA.Gate
open Pair Grouped

/-- A transfer to b whose ordinary cone receives a later contact from a,
with no subsequent contact in the opposite direction. -/
def Gap (es : History) (L : List Nat) (a b : Nat) : Prop :=
  ∃ p ∈ L, ∃ u v : History, es = u ++ (p,b)::v ∧
    (∃ i ∈ L, Root es L b p i ∧ (a,i) ∈ v) ∧ NoSend L v b (Zone es L a)

variable {es l s : History} {L : List Nat} {a b : Nat}

private theorem gap_first {u v : History} {e : Edge} (hf : fresh (u ++ e::v)) :
    e ∉ u := by
  intro h
  exact ((List.pairwise_append.mp hf).2.2 _ h _ List.mem_cons_self).1 rfl

private theorem gap_prefix {u v u' v' : History} {e : Edge} (hf : fresh es)
    (h : es = u ++ e::v) (h' : es = u' ++ e::v') : u = u' := by
  have left := gap_first (e:=e) (u:=u) (v:=v) (h ▸ hf)
  have right := gap_first (e:=e) (u:=u') (v:=v') (h' ▸ hf)
  rcases List.append_eq_append_iff.mp (h.symm.trans h') with
    ⟨w,eq,tail⟩ | ⟨w,eq,tail⟩
  · cases w with
    | nil => simpa using eq.symm
    | cons x w =>
      have ex : e = x := (List.cons.inj tail).1
      exact (right (by rw [eq]; simp [ex])).elim
  · cases w with
    | nil => simpa using eq
    | cons x w =>
      have ex : e = x := (List.cons.inj tail).1
      exact (left (by rw [eq]; simp [ex])).elim

/-- A cut just before the last contact (or the empty cut if none exists)
makes each later root transfer free of further forward contacts. -/
private theorem reverse_of_no_gap (base : Loose es L b a) (ab : (a,b) ∉ es)
    (ng : ¬Gap es L a b)
    (cut : (l = [] ∧ NoSend L es b (Zone es L a)) ∨
      ∃ x ∈ L, Zone es L a x ∧ ∃ s, es = l ++ (b,x)::s ∧ NoSend L s b (Zone es L a)) :
    Arrow es L b a := by
  have tail {p : Nat} (hp : p ∈ L) (np : (p,b) ∉ l) {u v : History}
      (e : es = u ++ (p,b)::v) : NoSend L v b (Zone es L a) := by
    rcases cut with ⟨_,all⟩ | ⟨x,_,_,s,eq,last⟩
    · intro i hi hz bi
      exact all i hi hz (by rw [e]; exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ bi)))
    · have post : es = (l ++ [(b,x)]) ++ s := by simp [eq]
      have fl : fresh ((l ++ [(b,x)]) ++ s) := post ▸ base.hf
      have pb : p ≠ b := fun h => (List.nodup_cons.mp base.nd).1
        (List.mem_cons_of_mem _ (h ▸ hp))
      have after : (p,b) ∈ s := by
        have mem : (p,b) ∈ (l ++ [(b,x)]) ++ s := by rw [← post,e]; simp
        exact (List.mem_append.mp mem).resolve_left (by simp [np,pb])
      exact fun i hi hz bi => last i hi hz (later_suffix fl (post.symm.trans e) after bi)
  have early : ∀ p ∈ L, (p,b) ∉ l → ∀ u v : History, es = u ++ (p,b)::v →
      ∀ i ∈ L, Root es L b p i → (a,i) ∈ es → (a,p) ∈ u := by
    intro p hp np u v e i hi area ai
    obtain ⟨u',v',q,e',_,qp,h⟩ := area
    subst q
    have na : a ∉ L := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).1
    rcases boundary base e' hp h hi ai (fun back => na (back_mem hp back)) with
      before | ⟨y,hy,back,ay⟩
    · rw [gap_prefix base.hf e e']
      exact before
    · exact (ng ⟨p,hp,u',v',e',⟨y,hy,⟨u',v',p,e',hp,rfl,back⟩,ay⟩,tail hp np e'⟩).elim
  have late (hn : ¬path a b es) : Miss es L b a l := by
    intro i hi area ai
    obtain ⟨u,v,p,e,hp,np,h⟩ := area
    have ap := early p hp np u v e i hi ⟨u,v,p,e,hp,rfl,h⟩ ai
    apply hn
    rw [e]
    exact join_path (pathOfEdge ap) (pathOfEdge List.mem_cons_self)
  refine ⟨l,?_,early,?_⟩
  · rcases cut with ⟨rfl,_⟩ | ⟨x,xl,zone,s,eq,_⟩
    · exact ⟨⟨es,rfl⟩,ab,late,.inl (fun _ _ hp => (List.not_mem_nil hp).elim)⟩
    · exact ⟨⟨_,eq.symm⟩,ab,late,.inr ⟨x,xl,zone,cut_cargo base.hf eq⟩⟩
  · rcases cut with ⟨rfl,_⟩ | ⟨x,xl,zone,s,eq,_⟩
    · exact .inl (fun _ ne p => (ne p).elim)
    · refine .inr ⟨x,xl,zone,?_⟩
      intro i _ ip
      rw [eq]
      exact join_path ip (pathOfEdge List.mem_cons_self)

theorem gap_of_forced (base : Loose es L b a) (ab : (a,b) ∉ es)
    (no : ¬ Arrow es L b a) : Gap es L a b := by
  apply Classical.byContradiction
  intro ng
  apply no
  let contact (e : Edge) := e.1 = b ∧ e.2 ∈ L ∧ Zone es L a e.2
  rcases last_match contact es with none | ⟨l,s,⟨v,x⟩,eq,h,last⟩
  · exact reverse_of_no_gap (l:=[]) base ab ng
      (.inl ⟨rfl,fun i hi hz bi => none _ bi ⟨rfl,hi,hz⟩⟩)
  · obtain ⟨rfl,xl,zone⟩ : v = b ∧ x ∈ L ∧ Zone es L a x := h
    exact reverse_of_no_gap (l:=l) base ab ng
      (.inr ⟨x,xl,zone,s,eq,fun i hi hz bi => last _ bi ⟨rfl,hi,hz⟩⟩)

end RA.Gate
