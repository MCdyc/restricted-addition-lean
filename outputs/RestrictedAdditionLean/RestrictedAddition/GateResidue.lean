import RestrictedAddition.RemainingMissing

namespace RA.Gate
open Pair Grouped

/-- An actual operation representing the direction. Use the direct edge
when it exists. Otherwise take the last contact in either direction. -/
def AtTime (es : History) (L : List Nat) (a b : Nat) (l : History) : Prop :=
  ∃ x s, es = l ++ (a,x)::s ∧
    (x = b ∨ ((a,b) ∉ es ∧ x ∈ L ∧ Zone es L b x ∧
      NoSend L s a (Zone es L b) ∧ NoSend L s b (Zone es L a)))

theorem OneWay.time {es : History} {L : List Nat} {a b : Nat} (h : OneWay es L a b) :
    ∃ l, AtTime es L a b l := by
  by_cases ab : (a,b) ∈ es
  · obtain ⟨l,s,e⟩ := List.append_of_mem ab
    exact ⟨l,b,s,e,.inl rfl⟩
  obtain ⟨p,_,u,v,eq,⟨i,hi,root,edge⟩,free⟩ := h.gap ab
  let test (e : Edge) := e.1 = a ∧ e.2 ∈ L ∧ Zone es L b e.2
  rcases last_match test v with none | ⟨k,s,⟨y,x⟩,split,hit,last⟩
  · exact (none _ edge ⟨rfl,hi,area_mono (fun _ _ => trivial) root⟩).elim
  obtain ⟨rfl,hx,z⟩ : y = a ∧ x ∈ L ∧ Zone es L b x := hit
  refine ⟨(u++[(p,b)])++k,x,s,by simp [eq,split],.inr ⟨ab,hx,z,?_,?_⟩⟩
  · exact fun j hj q e => last _ e ⟨rfl,hj,q⟩
  · intro j hj q e
    apply free j hj q
    rw [split]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ e))

/-- A local reduction with no additive slack. The three distinguished
rows are not required to be exceptional after padding a component. -/
def ThreeBound : Prop :=
  ∀ es L R t, Setup es L R t → 3 ≤ t → R.length = 3 →
    es.length ≤ unitBound (3+L.length) (t+1)

/-- Only this ordered configuration needs to be checked. The last
three arguments give concrete times in the original history. -/
structure Residue (es : History) (L : List Nat) (a b c t : Nat)
    (ab bc ca : History) : Prop where
  setup : Setup es L [a,b,c] t
  large : 3 ≤ t
  peak : ∀ M, Allocation es L [a,b,c] t M → Extreme es L [a,b,c] M c
  fixed : ∀ i ∈ L, ¬ Flexible es [a,b,c] t i
  reverse : hidden es c b
  first : OneWay es L a b
  second : OneWay es L b c
  third : OneWay es L c a
  ba : ¬path b a es
  ac : ¬path a c es
  onlyAB : path a b es → (a,b) ∈ es
  onlyBC : path b c es → (b,c) ∈ es
  onlyCA : path c a es → (c,a) ∈ es
  tab : AtTime es L a b ab
  tbc : AtTime es L b c bc
  tca : AtTime es L c a ca

variable {es : History} {L R : List Nat} {t : Nat}

theorem residue_of_violation (w : Setup es L R t) (sm : 3 ≤ t) (three : R.length = 3)
    (bad : unitBound (3+L.length) (t+1) < es.length) :
    ∃ a b c ab bc ca, [a,b,c].Perm R ∧ Residue es L a b c t ab bc ca := by
  have degs := degree_sum_on w.nd w.hi
  have sharp := (sharp_setup w (by omega)).2 (by intro e; simp [e] at three) (by
    rw [degs,three]
    exact bad)
  have no : ¬Covered es L R := by
    intro h
    have bound := covered_bound w (by omega) three h
    rw [degs,three] at bound
    exact Nat.not_le_of_lt bad bound
  have ag : ¬Along es L R := by
    intro h
    have bound := along_bound w (by omega) h
    rw [degs,three] at bound
    exact Nat.not_le_of_lt bad bound
  have one := single_hidden (List.nodup_append.mp w.nd).1 three (sharp_rows w sharp) no
  obtain ⟨a,b,c,p,h,ab,bc,ca,ba,ac,d,e,f⟩ :=
    reverse_cycle w three one (fun x => no (.inr (.inl x))) ag
  have wt := setup_perm w p
  have forced : Forced es L [a,b,c] t :=
    (sharp_setup wt (by simp; omega)).2 (by simp) (by rw [degree_sum_on wt.nd wt.hi]; exact bad)
  have ne : c ≠ b := fun eq => (List.nodup_cons.mp
    (List.nodup_cons.mp (List.nodup_append.mp wt.nd).1).2).1 (by simp [eq])
  have ex : Exposed es [a,b,c] c := ⟨by simp,b,by simp,ne,h⟩
  obtain ⟨l,hl⟩ := ab.time
  obtain ⟨k,hk⟩ := bc.time
  obtain ⟨r,hr⟩ := ca.time
  refine ⟨a,b,c,l,k,r,p,wt,sm,?_,?_,h,ab,bc,ca,ba,ac,d,e,f,hl,hk,hr⟩
  · intro M m
    obtain ⟨x,g⟩ := forced M m
    exact (g.source c ex).symm ▸ g
  · exact fun _ hi flex => (flex_limits wt forced hi flex).1 c ex

end RA.Gate
