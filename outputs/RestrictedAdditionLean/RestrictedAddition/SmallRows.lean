import RestrictedAddition.RowCount
import RestrictedAddition.RowStep
import RestrictedAddition.Equal

namespace RA

private theorem two_bound {n m : Nat} {es : History} (hm : 0 < m) (hs : m ≤ 2)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    ∀ a : State, (∀ i, a i ≤ m) → (∀ e ∈ es, a e.1 = 1 ∧ a e.2 = 1) →
      ∀ i, run a es i ≤ m := by
  induction es with
  | nil => exact fun _ ha _ => ha
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    intro a ha he
    have curr : a x = 1 ∧ a y = 1 := he (x,y) (by simp)
    have init : x < n ∧ y < n ∧ x ≠ y := by
      simpa using hi (x,y) (by simp)
    obtain ⟨dup,fresh'⟩ := List.pairwise_cons.mp hf
    have two : 2 ≤ m := by
      obtain ⟨S,hc,hlen⟩ := hr y init.2.1
      have hnd : [x,y].Nodup := by simp [init.2.2]
      have hsub : [x,y] ⊆ S := by
        have a := hc x (pathOfEdge (by simp))
        have b := hc y (pathRefl _ _)
        simp [List.cons_subset,a,b]
      exact Nat.le_trans (hnd.length_le_of_subset hsub) hlen
    have hr' : RowBound n m es := by
      intro i h
      obtain ⟨S,hc,hlen⟩ := hr i h
      exact ⟨S,fun z p => hc z (Or.inl p),hlen⟩
    apply ih (fun f hf => hi f (List.mem_cons_of_mem _ hf)) fresh' hr' (step a (x,y))
    · intro i
      simp only [step,curr.1,curr.2]
      split
      · exact two
      · exact ha i
    intro f hmem
    obtain ⟨u,v⟩ := f
    have pair : a u = 1 ∧ a v = 1 := he (u,v) (by simp [hmem])
    have later : u < n ∧ v < n ∧ u ≠ v := by
      simpa using hi (u,v) (by simp [hmem])
    obtain ⟨same,swap⟩ := dup (u,v) hmem
    have miss : u ≠ y ∧ v ≠ y := by
      have bad (z : Nat) (hz : z < n) (w : Nat) (hx : x ≠ w) (hy : y ≠ w)
          (px : path x z ((x,y)::es)) (py : path y z ((x,y)::es))
          (pw : path w z ((x,y)::es)) : False := by
        obtain ⟨S,hc,hlen⟩ := hr z hz
        have hnd : [x,y,w].Nodup := by simp [init.2.2,hx,hy]
        have hsub : [x,y,w] ⊆ S := by
          simp [List.cons_subset,hc x px,hc y py,hc w pw]
        have := hnd.length_le_of_subset hsub
        simp only [List.length_cons,List.length_nil] at this
        omega
      constructor
      · intro eq
        subst u
        exact bad v later.2.1 v (fun h => swap (by simp [h])) later.2.2
          (.inr ⟨rfl,pathOfEdge hmem⟩) (.inl (pathOfEdge hmem)) (pathRefl _ _)
      · intro eq
        subst v
        exact bad y init.2.1 u (fun h => same (by simp [h])) later.2.2.symm
          (pathOfEdge (by simp)) (pathRefl _ _) (.inl (pathOfEdge hmem))
    simpa [step,miss.1,miss.2] using pair

theorem small_rows {n m : Nat} {es : History}
    (hm : 0 < m) (hs : m ≤ 2) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) : es.length ≤ unitBound n m := by
  have h := two_bound hm hs hi hf hr (fun _ => 1) (fun _ => hm) (fun _ _ => ⟨rfl,rfl⟩)
  simpa using unit_bound List.nodup_range hi hf hm (fun i _ => h i)



namespace Rows
variable {n a b v w x y z u t : Nat} {es : History}

private theorem before (hg : Good n (es ++ [(a,b)])) : Good n es := by
  have sub := List.sublist_append_left es [(a,b)]
  refine ⟨fun e he => hg.1 e (sub.subset he), hg.2.1.sublist sub, ?_⟩
  intro i hi
  obtain ⟨S,hc,hl⟩ := hg.2.2 i hi
  exact ⟨S,fun j hp => hc j (pathMono sub hp),hl⟩

private theorem endpoints (hg : Good n (es ++ [(a,b)])) :
    a < n ∧ b < n ∧ a ≠ b := by
  simpa using hg.1 (a,b) (by simp)

private theorem stay_empty (h : EmptyRow n es v) (ne : v ≠ b) :
    EmptyRow n (es ++ [(a,b)]) v := by
  exact ⟨h.1, fun i => by simp [h.2 i,ne]⟩

private theorem stay_single (h : Single n es w x) (ne : w ≠ b) :
    Single n (es ++ [(a,b)]) w x := by
  refine ⟨h.1,by simp [h.2.1],fun i hi => h.2.2 i ?_⟩
  simpa [ne] using hi

private theorem stay_stale (h : Stale es w x t) :
    Stale (es ++ [(a,b)]) w x t :=
  ⟨h.1,h.2.1,by simp [h.2.2.1],pathMono (List.sublist_append_left _ _) h.2.2.2⟩

private theorem new_single (h : EmptyRow n es b) : Single n (es ++ [(a,b)]) b a := by
  exact ⟨h.1,by simp,fun i hi => by simpa [h.2 i] using hi⟩

private def Witness (n v : Nat) (es : History) : Prop :=
  ∃ w x, Single n es w x ∧ (x = v ∨ ∃ t, Stale es w x t ∧ t ≠ v)

private def Sole (n v : Nat) (es : History) : Prop :=
  EmptyRow n es v ∧ ∀ i, EmptyRow n es i → i = v

private theorem revInd {P : History → Prop} (base : P [])
    (succ : ∀ (es : History) (a b : Nat), P es → P (es ++ [(a,b)]))
    (es : History) : P es := by
  suffices ∀ l : History, P l.reverse by simpa using this es.reverse
  intro l
  induction l with
  | nil => exact base
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    rw [List.reverse_cons]
    exact succ l.reverse a b ih


private def Sep (es : History) (u x v y : Nat) : Prop :=
  u ≠ v ∧ (x ≠ y ∨ (∃ t, Stale es u x t) ∨ ∃ t, Stale es v y t)

private theorem flip (h : Sep es u x v y) : Sep es v y u x := by
  exact ⟨h.1.symm,h.2.imp Ne.symm Or.symm⟩

private def Three (n : Nat) (es : History) : Prop :=
  ∃ u v w x y z, Single n es u x ∧ Single n es v y ∧ Single n es w z ∧
    Sep es u x v y ∧ Sep es u x w z ∧ Sep es v y w z

private def move (a b u : Nat) : Nat := if u = b then a else u


/-- With only one untouched row v, at least one single has either v as
its sender or a third label different from v. -/
private theorem one_left (hn : 2 ≤ n) (hg : Good n es) (hv : Sole n v es) :
    Witness n v es := by
  induction es using revInd with
  | base =>
    have h₀ := hv.2 0 ⟨by omega,by simp⟩
    have h₁ := hv.2 1 ⟨by omega,by simp⟩
    omega
  | succ es a b ih =>
    have hab := (endpoints hg).2.2
    have vb : v ≠ b := by intro h; subst v; exact hv.1.2 a (by simp)
    by_cases hb : EmptyRow n es b
    · by_cases av : a = v
      · exact ⟨b,a,new_single hb,.inl av⟩
      have ha : ¬ EmptyRow n es a := fun h => av (hv.2 _ (stay_empty h hab))
      obtain ⟨x,hx,old,_⟩ := active_send hg ha
      by_cases xv : x = v
      · exact ⟨a,x,stay_single hx hab,.inl xv⟩
      · exact ⟨b,a,new_single hb,.inr ⟨x,old,xv⟩⟩
    have prev : Sole n v es := by
      refine ⟨⟨hv.1.1,fun x hx => hv.1.2 x (by simp [hx])⟩,?_⟩
      intro i hi
      exact hv.2 i (stay_empty hi (by intro e; subst i; contradiction))
    obtain ⟨w,x,hw,hcase⟩ := ih (before hg) prev
    by_cases wb : w = b
    · subst w
      have active : ¬ EmptyRow n es a := by
        intro h
        have av := prev.2 a h
        rcases hcase with xv | ⟨t,ht,ne⟩
        · have miss := (List.pairwise_append.mp hg.2.1).2.2 _ hw.2.1 (a,b) (by simp)
          exact miss.1 (by simp [av,xv])
        · exact ne ((stale_forces hg hw ht).trans av)
      obtain ⟨single,hno,_⟩ := second_send hg active hw
      exact ⟨a,x,stay_single single hab,.inl (hcase.resolve_right
        (fun ⟨t,ht,_⟩ => hno t ht))⟩
    · refine ⟨w,x,stay_single hw wb,?_⟩
      exact hcase.imp id fun ⟨t,ht,ne⟩ => ⟨t,stay_stale ht,ne⟩


private theorem move_single (hg : Good n (es ++ [(a,b)])) (ha : ¬ EmptyRow n es a)
    (hu : Single n es u x) : Single n (es ++ [(a,b)]) (move a b u) x := by
  unfold move
  split
  · next e => subst u; exact stay_single (second_send hg ha hu).1 (endpoints hg).2.2
  · next ne => exact stay_single hu ne

private theorem replace_sep (hg : Good n (es ++ [(a,b)])) (ha : ¬ EmptyRow n es a)
    (hb : Single n es b x) (hv : Single n es v y) (hs : Sep es b x v y) :
    Sep (es ++ [(a,b)]) a x v y := by
  obtain ⟨hx,nb,na⟩ := second_send hg ha hb
  have h : x ≠ y ∨ ∃ t, Stale es v y t :=
    hs.2.imp_right (fun p => p.resolve_left fun ⟨t,ht⟩ => nb t ht)
  constructor
  · intro av
    subst v
    have xy := hv.2.2 x hx.2.1
    subst y
    obtain ⟨t,ht⟩ := h.resolve_left (fun ne => ne rfl)
    exact na t ht
  · exact h.imp_right fun ⟨t,ht⟩ => .inr ⟨t,stay_stale ht⟩

private theorem move_sep (hg : Good n (es ++ [(a,b)])) (ha : ¬ EmptyRow n es a)
    (hu : Single n es u x) (hv : Single n es v y) (hs : Sep es u x v y) :
    Sep (es ++ [(a,b)]) (move a b u) x (move a b v) y := by
  by_cases ub : u = b
  · subst u
    simpa [move,hs.1.symm] using replace_sep hg ha hu hv hs
  by_cases vb : v = b
  · subst v
    simpa [move,ub] using flip (replace_sep hg ha hv hu (flip hs))
  simp only [move,ub,vb,ite_false]
  refine ⟨hs.1,hs.2.imp_right fun h => ?_⟩
  exact h.imp (fun ⟨t,ht⟩ => ⟨t,stay_stale ht⟩) (fun ⟨t,ht⟩ => ⟨t,stay_stale ht⟩)

/-- When the last untouched row b receives from a, both become singles.
The witness from the preceding stage differs from a, since any extra
label at a would have to be b. -/
private theorem none_left (hn : 2 ≤ n) (hg : Good n es) (hz : ∀ i, ¬ EmptyRow n es i) :
    Three n es := by
  induction es using revInd with
  | base => exact (hz 0 ⟨by omega,by simp⟩).elim
  | succ es a b ih =>
    have ab := (endpoints hg).2.2
    have ha : ¬ EmptyRow n es a := fun h => hz a (stay_empty h ab)
    by_cases hb : EmptyRow n es b
    · have prev : Sole n b es := by
        refine ⟨hb,fun i he => ?_⟩
        apply Classical.byContradiction
        exact fun ne => hz i (stay_empty he ne)
      obtain ⟨w,y,hw,hwc⟩ := one_left hn (before hg) prev
      obtain ⟨x,hx,old,only⟩ := active_send hg ha
      have bw : b ≠ w := by intro h; subst w; exact hb.2 y hw.2.1
      have aw : a ≠ w := by
        intro h
        subst w
        have xy := hx.2.2 y hw.2.1
        subst y
        rcases hwc with e | ⟨t,ht,ne⟩
        · exact old.1 e
        · exact ne (only t ht)
      refine ⟨b,a,w,a,x,y,new_single hb,stay_single hx ab,stay_single hw bw.symm,
        ⟨ab.symm,.inr (.inl ⟨x,old⟩)⟩,⟨bw,.inr (.inl ⟨x,old⟩)⟩,aw,?_⟩
      rcases hwc with e | ⟨t,ht,_⟩
      · exact .inl (fun h => old.1 (h.trans e))
      · exact .inr (.inr ⟨t,stay_stale ht⟩)
    · have prev : ∀ i, ¬ EmptyRow n es i := by
        intro i he
        exact hz i (stay_empty he (by intro e; subst i; contradiction))
      obtain ⟨u,v,w,x,y,z,hu,hv,hw,uv,uw,vw⟩ := ih (before hg) prev
      exact ⟨_,_,_,x,y,z,move_single hg ha hu,move_single hg ha hv,
        move_single hg ha hw,move_sep hg ha hu hv uv,
        move_sep hg ha hu hw uw,move_sep hg ha hv hw vw⟩

private theorem get_deficit (hn : 2 ≤ n) (hg : Good n es) : Deficit n es := by
  by_cases some : ∃ i, EmptyRow n es i
  · obtain ⟨v,hv⟩ := some
    by_cases uniq : ∀ i, EmptyRow n es i → i = v
    · obtain ⟨w,x,hw,_⟩ := one_left hn hg ⟨hv,uniq⟩
      exact .inr (.inl ⟨v,w,x,hv,hw⟩)
    left
    apply Classical.byContradiction
    exact fun h => uniq (fun i hi => Classical.byContradiction
      fun ne => h ⟨i,v,hi,hv,ne⟩)
  · obtain ⟨u,v,w,x,y,z,hu,hv,hw,uv,uw,vw⟩ := none_left 
      hn hg (fun i h => some ⟨i,h⟩)
    exact .inr (.inr ⟨u,v,w,x,y,z,hu,hv,hw,uv.1,uw.1,vw.1⟩)

end Rows


/-- The uniform set conjecture for all numbers of rows and up to three
distinct initial labels in each final row. -/
theorem small_rows_three {n m : Nat} {es : History}
    (hm : 0 < m) (hs : m ≤ 3) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n m es) : es.length ≤ unitBound n m := by
  by_cases two : m ≤ 2
  · exact small_rows hm two hi hf hr
  have eq : m = 3 := by omega
  subst m
  by_cases hn : 2 ≤ n
  · have good : Rows.Good n es := ⟨hi,hf,hr⟩
    exact Rows.deficit_bound hn good (Rows.get_deficit hn good)
  cases es with
  | nil => exact Nat.zero_le _
  | cons e es =>
    have h : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by simpa using hi e (by simp)
    omega

end RA
