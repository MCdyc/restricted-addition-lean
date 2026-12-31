import RestrictedAddition.EarlyDefs

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

/-- The first high row receives from a. Hence any witnessing parent belongs
to the earlier part of the history. Its cone contains q, so every indirect
input to v lies on the outside boundary of the early region at the next cut. -/
private theorem witness {v w : Nat} {l m : History} (k : Basic es L a b c t)
    (large : 3 ≤ t) (hv : v ∈ [a,b,c]) (ne : a ≠ v)
    (base : Loose es L v w) (opp : Loose es L w v) (link : Link es L v w m)
    (before : l ⊆ m) (avoid : NoSend L es a (Late es L v l)) :
    ∀ q, Rich es L t v q → ∃ j ∈ L, (j,v) ∈ l ∧ H es L t v j ∧
      (∀ i ∈ L, D es v i → Zone es L w i ∨ D es w i) := by
  intro q rich
  have aq : (a,q) ∈ es := by
    apply Classical.byContradiction
    intro no
    have av := k.avoid v hv q rich.mem rich.high.1
    have low := k.high1 q rich.mem rich.high.2 a (by simp) v hv ne no av
    have two := rich.two
    omega
  obtain ⟨u,s,j,cut,jl,_,walk⟩ := rich.high.1
  have root : Root es L v j q := ⟨u,s,j,cut,jl,rfl,walk⟩
  have jv : (j,v) ∈ l := by
    apply Classical.byContradiction
    intro no
    exact avoid q rich.mem ⟨u,s,j,cut,jl,no,walk⟩ aq
  have jz : Zone es L v j := area_parents jl trivial (by rw [cut]; simp)
  have high : High es L t j := by
    apply Nat.lt_of_not_ge
    intro low
    have earlier := rich.earlier j jl (.inl ⟨low,k.avoid v hv j jl jz⟩)
    exact Nat.not_lt_of_ge (k.back v hv j jl q rich.mem root) earlier
  refine ⟨j,jl,jv,⟨jz,high⟩,?_⟩
  intro i hi di
  have early : Early es L v m q := ⟨u,s,j,cut,jl,before jv,walk⟩
  have out : ¬Early es L v m i := fun e =>
    rich.out i hi di (area_mono (fun _ _ => trivial) e)
  have ctrl := control base (toC base opp link)
  have step := (ctrl.2 i hi ⟨out,q,rich.mem,early,rich.pred i hi di⟩).2
  rcases step with pathw | zn
  · by_cases edge : (i,w) ∈ es
    · exact .inl (area_parents hi trivial edge)
    · exact .inr ⟨pathw,edge⟩
  · exact .inl zn

theorem wtB (d : Data es L a b c t ab bc ca) (k : Basic es L a b c t)
    (avoid : NoSend L es a (Late es L b ab)) :
    ∀ q, Rich es L t b q → ∃ j ∈ L, (j,b) ∈ ab ∧ H es L t b j ∧
      (∀ i ∈ L, D es b i → Zone es L c i ∨ D es c i) := by
  obtain ⟨lab,_,lbc,lcb⟩ := Tour.loose_triple (a:=a) (b:=b) (c:=c) (D:=[])
    d.r.setup (List.Perm.refl _)
  have e := d.r.tab.link lab d.r.first.rev
  have f := d.r.tbc.link lbc d.r.second.rev
  have before : ab ⊆ bc := by
    rcases List.prefix_or_prefix_of_prefix e.pre f.pre with h | h
    · exact h.subset
    · exact (Nat.not_lt_of_ge h.length_le d.lt).elim
  have ne : a ≠ b := fun he => (List.nodup_cons.mp lab.nd).1 (List.mem_cons.mpr (.inl he))
  exact witness k d.r.large (by simp) ne lbc lcb f before avoid

theorem wtC (d : Data es L a b c t ab bc ca) (k : Basic es L a b c t)
    (avoid : NoSend L es a (Late es L c ca)) :
    ∀ q, Rich es L t c q → ∃ j ∈ L, (j,c) ∈ ca ∧ H es L t c j ∧
      (∀ i ∈ L, D es c i → Zone es L a i ∨ D es a i) := by
  obtain ⟨_,lac,_,_⟩ := Tour.loose_triple (a:=a) (b:=b) (c:=c) (D:=[])
    d.r.setup (List.Perm.refl _)
  have lca : Loose es L c a :=
    ⟨lac.hi,lac.hf,(List.Perm.swap c a L).nodup lac.nd,lac.ho,lac.hc⟩
  have f := d.r.tca.link lca d.r.third.rev
  have ne : a ≠ c := fun he => (List.nodup_cons.mp lac.nd).1 (List.mem_cons.mpr (.inl he))
  exact witness k d.r.large (by simp) ne lca lac f (List.Subset.refl _) avoid

end RA.Early

