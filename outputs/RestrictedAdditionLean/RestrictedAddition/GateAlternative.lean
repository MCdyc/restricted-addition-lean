import RestrictedAddition.GatePivot

namespace RA.Gate
open Pair Grouped

variable {es : History} {L R : List Nat} {a b : Nat}

private theorem soft_contact {l s : History} {x : Nat}
    (base : Loose es L a b) (rev : (b,a) ∉ es)
    (eq : es = l ++ (a,x)::s) (hx : x ∈ L) (z : Zone es L b x)
    (last : NoSend L s b (Zone es L a)) : Soft es L a b := by
  exact ⟨l,contact_link base rev eq (.inr ⟨hx,z⟩) last,
    .inr ⟨x,hx,z,by rw [eq]; simp,cut_cargo base.hf eq⟩⟩

/-- For an unused pair, choose the last contact with the opposite
    cone. If both cones were avoided, the empty prefix suffices. -/
theorem soft_total (lab : Loose es L a b) (lba : Loose es L b a)
    (ab : (a,b) ∉ es) (ba : (b,a) ∉ es) : Soft es L a b ∨ Soft es L b a := by
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Zone es L b e.2) ∨ (e.1 = b ∧ Zone es L a e.2))
  rcases last_match contact es with no | ⟨l,s,⟨v,x⟩,eq,⟨hx,h⟩,last⟩
  · have avoid : NoSend L es b (Zone es L a) :=
      fun i hi area bi => no _ bi ⟨hi,.inr ⟨rfl,area⟩⟩
    exact .inl ⟨[],empty_link ba (.inl avoid),.inl (fun _ _ => List.not_mem_nil)⟩
  · change v = a ∧ _ ∨ v = b ∧ _ at h
    rcases h with ⟨rfl,hb⟩ | ⟨rfl,ha⟩
    · exact .inl (soft_contact lab ba eq hx hb
        fun _ hi area bi => last _ bi ⟨hi,.inr ⟨rfl,area⟩⟩)
    · exact .inr (soft_contact lba ab eq hx ha
        fun _ hi area ai => last _ ai ⟨hi,.inl ⟨rfl,area⟩⟩)

private theorem absent (f : EventFree es L R es) (ha : a ∈ R) (hb : b ∈ R)
    (ne : a ≠ b) : (a,b) ∉ es :=
  fun edge => f _ edge ⟨a,ha,b,hb,ne,rfl,.inl rfl⟩

private theorem no_event_pair (f : EventFree es L R es) (ha : a ∈ R) (hb : b ∈ R)
    (ne : a ≠ b) : Points es L a b := by
  have ab := absent f ha hb ne
  have ba := absent f hb ha ne.symm
  apply empty_cut ba
  left
  rintro x hx ⟨l,s,p,eq,hp,_,back⟩ edge
  have pa : (p,a) ∈ es := by rw [eq]; simp
  have hit : Hit es L b a p := ⟨hp,x,hx,⟨l,s,p,eq,hp,rfl,back⟩,edge⟩
  exact f _ pa ⟨b,hb,a,ha,ne.symm,rfl,.inr ⟨ba,ab,hit⟩⟩

theorem no_event {t c : Nat} (w : Setup es L [a,b,c] t)
    (f : EventFree es L [a,b,c] es) :
    Points es L a b ∧ Points es L a c ∧ Points es L b c := by
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  exact ⟨no_event_pair f (by simp) (by simp) nd.1.1,
    no_event_pair f (by simp) (by simp) nd.1.2,no_event_pair f (by simp) (by simp) nd.2⟩

theorem setup_perm {t : Nat} {S : List Nat}
    (w : Setup es L R t) (p : S.Perm R) : Setup es L S t := by
  have pm := p.append_right L
  refine ⟨?_,w.hf,pm.symm.nodup w.nd,w.ho,w.hc,fun i hi => w.cap i (pm.subset hi)⟩
  intro e he
  obtain ⟨x,y,ne⟩ := w.hi e he
  exact ⟨pm.symm.subset x,pm.symm.subset y,ne⟩

end RA.Gate

