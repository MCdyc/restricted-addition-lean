import RestrictedAddition.GateLink

namespace RA.Gate
open Pair Grouped

def Strict (es : History) (L : List Nat) (a b : Nat) (l : History) : Prop :=
  Link es L a b l ∧
  (∀ p ∈ L, (p,a) ∉ l → ∀ u v : History, es = u ++ (p,a)::v →
    ∀ i ∈ L, Area es L a (fun j => j=p) i → (b,i) ∈ es → (b,p) ∈ u) ∧
  ((∀ i, i ≠ a → path i a l → path i b es) ∨
    ∃ x ∈ L, Zone es L b x ∧ ∀ i, i ≠ a → path i a l → path i x es)

def Arrow (es : History) (L : List Nat) (a b : Nat) := ∃ l, Strict es L a b l

variable {es l s : History} {L : List Nat} {a b : Nat}

private theorem first_occurrence {u v : History} {e : Edge} (hf : fresh (u ++ e::v)) :
    e ∉ u := by
  intro h
  exact ((List.pairwise_append.mp hf).2.2 _ h _ List.mem_cons_self).1 rfl

private theorem unique_prefix {u v u' v' : History} {e : Edge} (hf : fresh es)
    (h : es = u ++ e::v) (h' : es = u' ++ e::v') : u = u' := by
  have left := first_occurrence (e:=e) (u:=u) (v:=v) (h ▸ hf)
  have right := first_occurrence (e:=e) (u:=u') (v:=v') (h' ▸ hf)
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

/-- After the last reverse contact, a direct transfer to a late cone
must have reached the root before that root sent its own labels. -/
private theorem strict_contact {x : Nat} (base : Loose es L a b) (rev : (b,a) ∉ es)
    (eq : es = l ++ (a,x)::s) (hx : x = b ∨ x ∈ L ∧ Zone es L b x)
    (last : NoSend L s b (Zone es L a)) : Strict es L a b l := by
  refine ⟨contact_link base rev eq hx last,?_,?_⟩
  · intro p hp np u v e i hi area bi
    obtain ⟨u',v',q,e',_,qp,h⟩ := area
    subst q
    have nb : b ∉ L := (List.nodup_cons.mp (List.nodup_cons.mp base.nd).2).1
    rcases boundary base e' hp h hi bi (fun back => nb (back_mem hp back)) with
      before | ⟨y,hy,back,by'⟩
    · rw [unique_prefix base.hf e e']
      exact before
    · have fl : fresh (l ++ (a,x)::s) := eq ▸ base.hf
      have pa : (p,a) ∈ l ++ (a,x)::s := by rw [← eq,e']; simp
      have late := later_suffix fl (eq.symm.trans e') ((List.mem_append.mp pa).resolve_left np) by'
      have ne : (b,y) ≠ (a,x) := by
        intro same
        have ba : b = a := congrArg Prod.fst same
        exact (List.nodup_cons.mp base.nd).1 (List.mem_cons.mpr (.inl ba.symm))
      exact (last y hy ⟨u',v',p,e',hp,trivial,back⟩ ((List.mem_cons.mp late).resolve_left ne)).elim
  · have pass (i : Nat) (_ : i ≠ a) (ip : path i a l) : path i x es := by
      rw [eq]
      exact join_path ip (pathOfEdge List.mem_cons_self)
    rcases hx with rfl | ⟨xl,zone⟩
    · exact .inl pass
    · exact .inr ⟨x,xl,zone,pass⟩

theorem arrow_direct (lab : Loose es L a b) (ab : (a,b) ∈ es) : Arrow es L a b := by
  obtain ⟨l,s,eq⟩ := List.append_of_mem ab
  refine ⟨l,strict_contact lab (fresh_asymm lab.hf (lab.hi _ ab) ab) eq (.inl rfl) ?_⟩
  intro z hz zone bz
  have az : a ≠ z := fun h => (List.nodup_cons.mp lab.nd).1
    (List.mem_cons_of_mem _ (h.symm ▸ hz))
  apply area_nosend_loose lab _ z hz zone
  apply lab.hc a z hz az
  rw [eq]
  exact join_path (pathRefl _ l)
    (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge bz⟩)

/-- In the absence of a direct pair the last contact with either
opposite zone determines the direction. An empty cut covers no contacts. -/
theorem arrow_total (lab : Loose es L a b) (lba : Loose es L b a) :
    Arrow es L a b ∨ Arrow es L b a := by
  by_cases ab : (a,b) ∈ es
  · exact .inl (arrow_direct lab ab)
  by_cases ba : (b,a) ∈ es
  · exact .inr (arrow_direct lba ba)
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Zone es L b e.2) ∨ (e.1 = b ∧ Zone es L a e.2))
  rcases last_match contact es with no | ⟨l,s,⟨v,x⟩,eq,⟨hx,h⟩,last⟩
  · have none : NoSend L es b (Zone es L a) :=
      fun i hi area bi => no _ bi ⟨hi,.inr ⟨rfl,area⟩⟩
    refine .inl ⟨[],empty_link ba (.inl none),?_,.inl ?_⟩
    · intro p _ _ u v _ i hi area bi
      exact (none i hi (area_mono (fun _ _ => trivial) area) bi).elim
    · intro i ne ip
      exact (ne ip).elim
  · change v = a ∧ _ ∨ v = b ∧ _ at h
    rcases h with ⟨rfl,hb⟩ | ⟨rfl,ha⟩
    · exact .inl ⟨l,strict_contact lab ba eq (.inr ⟨hx,hb⟩)
        fun i hi area bi => last _ bi ⟨hi,.inr ⟨rfl,area⟩⟩⟩
    · exact .inr ⟨l,strict_contact lba ab eq (.inr ⟨hx,ha⟩)
        fun i hi area ai => last _ ai ⟨hi,.inl ⟨rfl,area⟩⟩⟩

end RA.Gate
