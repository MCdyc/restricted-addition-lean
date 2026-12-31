import RestrictedAddition.PairSplit

namespace RA.Pair

variable {es : History} {L : List Nat} {a b : Nat}

theorem Base.swap (h : Base es L a b) : Base es L b a := by
  have p : (a::b::L).Perm (b::a::L) := List.Perm.swap _ _ _
  refine ⟨?_,h.hf,p.nodup h.nd,h.ho,h.hc⟩
  intro e he
  obtain ⟨ha,hb,ne⟩ := h.hi _ he
  exact ⟨p.subset ha,p.subset hb,ne⟩

/-- Either the late part avoids both exceptional senders, or b is
already known by a and consumes one of its label slots. -/
def Ready (es : History) (L : List Nat) (a b : Nat) : Prop :=
  ∃ P Q U E D : Pred, ∃ k : Nat, Cut es L a b P Q U E D ∧ k ≤ 1 ∧
    (k = 0 → NoSend L es b Q) ∧ (k = 1 → path b a es ∧ ∀ i, ¬P i) ∧
    (∀ i, P i ∨ Q i → Area es L a (fun _ => True) i) ∧
    (∀ i, U i → Area es L b (fun _ => True) i)

private abbrev whole (es : History) (L : List Nat) (a : Nat) :=
  Area es L a (fun _ => True)

private theorem full_ext (base : Base es L a b) (i : Nat) (hi : i ∈ L)
    (he : Ext L es (whole es L a) i) : Knows es a i := by
  obtain ⟨l,s,p,eq,_,_,h⟩ := area_ext base hi he
  unfold Knows
  rw [eq]
  have sub : [(i,p),(p,a)].Sublist (l ++ (p,a)::s) := by
    exact (List.singleton_sublist.mpr h).append
      (List.singleton_sublist.mpr List.mem_cons_self)
  apply pathMono sub
  exact .inr ⟨rfl,pathOfEdge List.mem_cons_self⟩

private theorem plain (base : Base es L a b) (rev : (b,a) ∉ es)
    (h : NoSend L es b (whole es L a) ∨ path b a es) : Ready es L a b := by
  have c : Cut es L a b (fun _ => False) (whole es L a) (whole es L b)
      (fun _ => False) (Parents es a) := by
    refine ⟨rev, by simp,fun _ _ e => e.elim,?_,?_,fun _ _ e => e.elim,
      area_nosend base _,area_nosend base.swap _,h,?_,full_ext base,full_ext base.swap⟩
    · exact fun _ hi he => area_parents hi trivial he
    · exact fun _ hi he => area_parents hi trivial he
    · rintro _ _ ⟨_,_,_,e,_⟩
      contradiction
  rcases h with h | h
  · exact ⟨_,_,_,_,_,0,c,by decide,fun _ => h,by simp,
      fun _ he => he.resolve_left id, fun _ => id⟩
  · exact ⟨_,_,_,_,_,1,c,by decide,by simp,fun _ => ⟨h,fun _ e => e⟩,
      fun _ he => he.resolve_left id, fun _ => id⟩

private theorem crossing {l s : History} {x : Nat} (base : Base es L a b)
    (rev : (b,a) ∉ es) (hn : ¬path b a es) (eq : es = l ++ (a,x)::s)
    (hx : x = b ∨ x ∈ L ∧ whole es L b x)
    (last : NoSend L s b (whole es L a)) : Ready es L a b := by
  obtain ⟨_,_,_,_,_,c,h,pq,u⟩ := split_cut base rev hn eq hx last
  exact ⟨_,_,_,_,_,0,c,by decide,fun _ => h,by simp,pq,u⟩

private theorem linked (base : Base es L a b) (he : (a,b) ∈ es) :
    Ready es L a b := by
  have rev := fresh_asymm base.hf (base.hi _ he).2.2 he
  by_cases hn : path b a es
  · exact plain base rev (.inr hn)
  obtain ⟨l,s,eq⟩ := List.append_of_mem he
  apply crossing base rev hn eq (.inl rfl)
  intro i hi ha late
  have ne : a ≠ i := fun e => (List.nodup_cons.mp base.nd).1
    (List.mem_cons_of_mem _ (e.symm ▸ hi))
  apply area_nosend base _ i hi ha
  apply base.hc _ _ hi ne
  rw [eq]
  apply pathMono (List.sublist_append_right _ _)
  exact .inr ⟨rfl,pathOfEdge late⟩

theorem last_match (P : Edge → Prop) (f : History) :
    (∀ e ∈ f, ¬P e) ∨ ∃ l s e, f = l ++ e::s ∧ P e ∧ ∀ g ∈ s, ¬P g := by
  induction f with
  | nil => exact .inl (by simp)
  | cons e f ih =>
    rcases ih with no | ⟨l,s,g,eq,p,hs⟩
    · by_cases p : P e
      · exact .inr ⟨[],f,e,rfl,p,no⟩
      · exact .inl (by simpa using And.intro p no)
    · exact .inr ⟨e::l,s,g,by rw [eq]; rfl,p,hs⟩

/-- If the pair itself was used, that operation separates the two
families. Otherwise use the last transfer into the opposite area. -/
theorem orient (base : Base es L a b) : Ready es L a b ∨ Ready es L b a := by
  by_cases ab : (a,b) ∈ es
  · exact .inl (linked base ab)
  by_cases ba : (b,a) ∈ es
  · exact .inr (linked base.swap ba)
  by_cases hba : path b a es
  · exact .inl (plain base ba (.inr hba))
  by_cases hab : path a b es
  · exact .inr (plain base.swap ab (.inr hab))
  let P := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ whole es L b e.2) ∨ (e.1 = b ∧ whole es L a e.2))
  rcases last_match P es with no | ⟨l,s,⟨v,x⟩,eq,⟨hx,h⟩,last⟩
  · exact .inl (plain base ba (.inl fun i hi ha e => no _ e ⟨hi,.inr ⟨rfl,ha⟩⟩))
  · change v = a ∧ _ ∨ v = b ∧ _ at h
    rcases h with ⟨rfl,hb⟩ | ⟨rfl,ha⟩
    · exact .inl (crossing base ba hba eq (.inr ⟨hx,hb⟩)
        fun i hi hv e => last _ e ⟨hi,.inr ⟨rfl,hv⟩⟩)
    · exact .inr (crossing base.swap ab hab eq (.inr ⟨hx,ha⟩)
        fun i hi hv e => last _ e ⟨hi,.inl ⟨rfl,hv⟩⟩)

end RA.Pair
