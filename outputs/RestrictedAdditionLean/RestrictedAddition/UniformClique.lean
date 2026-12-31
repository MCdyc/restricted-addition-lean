import RestrictedAddition.NearFull
import RestrictedAddition.BridgeDefs

namespace RA

/-- Follow an active representative of each vertex of the clique. At
an internal transfer the receiver represents both previous groups. -/
theorem clique_path {C : List Nat} {es : History}
    (hd : C.Nodup) (hne : C ≠ [])
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj es x y) :
    ∃ y ∈ C, ∀ x ∈ C, path x y es := by
  induction es generalizing C with
  | nil =>
    refine ⟨_,List.head_mem hne,?_⟩
    intro x hx
    change x = C.head hne
    apply Classical.byContradiction
    intro h
    have := hc _ hx _ (List.head_mem hne) h
    simp [adj] at this
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : a ∈ C ∧ b ∈ C ∧ a ≠ b
    · obtain ⟨_,hb,ab⟩ := h
      have hbe := (List.mem_erase_of_ne ab.symm).mpr hb
      have rest : ∀ x ∈ C.erase a, ∀ y ∈ C.erase a, x ≠ y → adj es x y := by
        intro x hx y hy xy
        obtain ⟨xa,hx⟩ := hd.mem_erase_iff.mp hx
        obtain ⟨ya,hy⟩ := hd.mem_erase_iff.mp hy
        simpa [adj,xa,ya] using hc _ hx _ hy xy
      obtain ⟨y,hy,reach⟩ := ih (hd.erase a) (List.ne_nil_of_mem hbe) rest
      refine ⟨y,List.mem_of_mem_erase hy,?_⟩
      intro x hx
      by_cases xa : x = a
      · exact .inr ⟨xa,reach _ hbe⟩
      · exact .inl (reach _ ((List.mem_erase_of_ne xa).mpr hx))
    · have rest : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj es x y := by
        intro x hx y hy xy
        have edge := hc _ hx _ hy xy
        simp only [adj,List.mem_cons,Prod.mk.injEq] at edge
        rcases edge with (⟨rfl,rfl⟩ | e) | (⟨rfl,rfl⟩ | e)
        · exact (h ⟨hx,hy,xy⟩).elim
        · exact .inl e
        · exact (h ⟨hy,hx,xy.symm⟩).elim
        · exact .inr e
      obtain ⟨y,hy,reach⟩ := ih hd hne rest
      exact ⟨y,hy,fun x hx => .inl (reach _ hx)⟩

/-- The uniform row-size hypothesis for an arbitrary list of vertices. -/
def RowBoundOn (V : List Nat) (m : Nat) (es : History) : Prop :=
  ∀ y ∈ V, ∃ S : List Nat, Covers es y S ∧ S.length ≤ m

theorem rowBoundOn_range {n m : Nat} {es : History} :
    RowBoundOn (List.range n) m es ↔ RowBound n m es := by
  simp [RowBoundOn,RowBound]

theorem clique_row_bound {C V : List Nat} {es : History} {m : Nat}
    (hd : C.Nodup) (hsub : C ⊆ V) (hr : RowBoundOn V m es)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj es x y) : C.length ≤ m := by
  by_cases empty : C = []
  · simp [empty]
  obtain ⟨y,hy,reach⟩ := clique_path hd empty hc
  obtain ⟨S,cover,hlen⟩ := hr y (hsub hy)
  exact Nat.le_trans (hd.length_le_of_subset (fun {x} hx => cover x (reach _ hx))) hlen

/-- Deleting at most one endpoint per absent pair leaves a clique.
Consequently the number of missing pairs is at least |V| - m. -/
theorem row_missing {V : List Nat} {es : History} {m : Nat}
    (hd : V.Nodup) (hi : inside V es) (hf : fresh es) (hr : RowBoundOn V m es) :
    V.length - m ≤ unitBound V.length V.length - es.length := by
  let q := unitBound V.length V.length - es.length
  obtain ⟨C,hc,hs,_,hl,pairs⟩ := extend_clique (q:=q) hd hi hf
    (by unfold q; omega) (List.nil_subset V) (by simp)
  have h := clique_row_bound hc hs hr pairs
  unfold q at hl
  omega

theorem uniform_missing {n m : Nat} {es : History}
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    n - m ≤ unitBound n n - es.length := by
  simpa only [List.length_range] using
    row_missing List.nodup_range hi hf (rowBoundOn_range.mpr hr)

private theorem large_cap {n m : Nat} (h : n ≤ m) :
    unitBound n m = unitBound n n := by
  unfold unitBound
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  omega

theorem uniform_near {n m : Nat} {es : History} (hm : 0 < m) (hn : n ≤ m+1)
    (hi : inside (List.range n) es) (hf : fresh es) (hr : RowBound n m es) :
    es.length ≤ unitBound n m := by
  by_cases h : n ≤ m
  · rw [large_cap h]
    simpa using pair_bound List.nodup_range hi hf
  have en : n = m + 1 := by omega
  subst n
  have miss := uniform_missing hi hf hr
  have eq : unitBound (m+1) m + 1 = unitBound (m+1) (m+1) := by
    unfold unitBound
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    have h' := large_cap (show m ≤ m + 1 by omega)
    unfold unitBound at h'
    omega
  omega


namespace Matching
variable {a b c d : Nat} {U V : List Nat} {es : History}

private def Three (es : History) (a b c d y : Nat) : Prop :=
  (path a y es ∧ path c y es ∧ path d y es) ∨
  (path b y es ∧ path c y es ∧ path d y es) ∨
  (path a y es ∧ path b y es ∧ path c y es) ∨
  (path a y es ∧ path b y es ∧ path d y es)

private theorem send_last {x a b : Nat} {es : History} (hne : a ≠ b)
    (h : path x a (es ++ [(a,b)])) : path x b (es ++ [(a,b)]) := by
  induction es generalizing x with
  | nil => simp [path,Ne.symm hne] at h; subst x; exact pathOfEdge (by simp)
  | cons e es ih =>
    rcases h with hp | ⟨eq,hp⟩
    · exact .inl (ih hp)
    · exact .inr ⟨eq,ih hp⟩

/-- The final sender can always be replaced by its receiver. -/
theorem omit_one (hi : inside V es) (hn : es ≠ []) :
    ∃ p ∈ V, ∀ y ∈ V, ∃ z ∈ V.erase p, ∀ x, path x y es → path x z es := by
  obtain ⟨rs,⟨u,v⟩,eq⟩ := (List.eq_nil_or_concat es).resolve_left hn
  rw [List.concat_eq_append] at eq
  subst es
  obtain ⟨hu,hv,ne⟩ : u ∈ V ∧ v ∈ V ∧ u ≠ v := hi (u,v) (by simp)
  refine ⟨u,hu,?_⟩
  intro y hy
  by_cases e : y = u
  · subst y
    exact ⟨v,(List.mem_erase_of_ne ne.symm).mpr hv,fun _ => send_last ne⟩
  · exact ⟨y,(List.mem_erase_of_ne e).mpr hy,fun _ => id⟩

private theorem Three.lift {es fs : History} {y z : Nat} (h : Three es a b c d y)
    (hp : ∀ x, path x y es → path x z fs) : Three fs a b c d z := by
  unfold Three at *
  rcases h with h | h | h | h
  · exact .inl ⟨hp _ h.1,hp _ h.2.1,hp _ h.2.2⟩
  · exact .inr (.inl ⟨hp _ h.1,hp _ h.2.1,hp _ h.2.2⟩)
  · exact .inr (.inr (.inl ⟨hp _ h.1,hp _ h.2.1,hp _ h.2.2⟩))
  · exact .inr (.inr (.inr ⟨hp _ h.1,hp _ h.2.1,hp _ h.2.2⟩))

/-- Distinct holes in the universal vertices need distinct witnesses. -/
theorem holes {W : List Nat} (hd : U.Nodup)
    (h : ∀ u ∈ U, ∃ z ∈ W, ¬ path u z es ∧ ∀ x ∈ U, x ≠ u → path x z es) :
    ∃ L : List Nat, L.Nodup ∧ L ⊆ W ∧ L.length = U.length ∧
      ∀ z ∈ L, ¬ ∀ x ∈ U, path x z es := by
  classical
  let f (u : Nat) := if hu : u ∈ U then Classical.choose (h u hu) else 0
  have spec (u) (hu : u ∈ U) :
      f u ∈ W ∧ ¬ path u (f u) es ∧ ∀ x ∈ U, x ≠ u → path x (f u) es := by
    simpa only [f,dite_eq_left hu] using Classical.choose_spec (h u hu)
  refine ⟨U.map f,?_,?_,List.length_map _,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hd
    intro u v hu hv ne eq
    have p := (spec v hv).2.2 u hu ne
    rw [← eq] at p
    exact (spec u hu).2.1 p
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (spec u hu).1
  · intro z hz all
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (spec u hu).2.1 (all _ hu)

private def Edges (a b c d : Nat) (U : List Nat) (es : History) : Prop :=
  ∀ x ∈ (a::b::c::d::U), ∀ y ∈ (a::b::c::d::U), x ≠ y →
    ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
      (x = c ∧ y = d) ∨ (x = d ∧ y = c)) → adj es x y

private theorem restrict (hc : Edges a b c d U es) :
    ∃ fs, fs.Sublist es ∧ inside (a::b::c::d::U) fs ∧ Edges a b c d U fs := by
  let W := a::b::c::d::U
  let fs := es.filter (fun e => decide (e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2))
  have mem {x y} : (x,y) ∈ fs ↔ (x,y) ∈ es ∧ x ∈ W ∧ y ∈ W ∧ x ≠ y := by simp [fs]
  refine ⟨fs,List.filter_sublist,?_,?_⟩
  · intro ⟨u,v⟩ hm
    exact (mem.mp hm).2
  · intro x hx y hy ne ok
    exact (hc x hx y hy ne ok).imp (fun h => mem.mpr ⟨h,hx,hy,ne⟩)
      (fun h => mem.mpr ⟨h,hy,hx,ne.symm⟩)

private theorem four {p : Nat} (hd : (a::b::c::d::U).Nodup) (hc : Edges a b c d U es)
    (lift : ∀ y ∈ (a::b::c::d::U), ∃ z ∈ (a::b::c::d::U).erase p,
      ∀ x, path x y es → path x z es)
    (bad : ¬ ∃ y ∈ (a::b::c::d::U), (∀ x ∈ U, path x y es) ∧ Three es a b c d y) :
    ∃ F : List Nat, F.Nodup ∧ F ⊆ (a::b::c::d::U).erase p ∧ F.length = 4 ∧
      ∀ z ∈ F, ∀ x ∈ U, path x z es := by
  let W := (a::b::c::d::U).erase p
  let all (y : Nat) := ∀ x ∈ U, path x y es
  have pair (r s : Nat) (hr : r = a ∨ r = b) (hs : s = c ∨ s = d) :
      ∃ z ∈ W, all z ∧ path r z es ∧ path s z es := by
    have sub : (r::s::U) ⊆ (a::b::c::d::U) := by
      intro x hx
      simp only [List.mem_cons] at *
      grind
    have hd' : (r::s::U).Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at hd ⊢
      grind
    have hc' : ∀ x ∈ (r::s::U), ∀ y ∈ (r::s::U), x ≠ y → adj es x y := by
      intro x hx y hy ne
      apply hc _ (sub hx) _ (sub hy) ne
      simp only [List.nodup_cons,List.mem_cons,not_or] at hd hx hy
      grind
    obtain ⟨y,hy,reach⟩ := clique_path hd' (by simp) hc'
    obtain ⟨z,hz,hz'⟩ := lift _ (sub hy)
    exact ⟨z,hz,fun x hx => hz' _ (reach x (by simp [hx])),
      hz' _ (reach _ (by simp)),hz' _ (reach _ (by simp))⟩
  obtain ⟨i,mi,ui,ai,ci⟩ := pair a c (.inl rfl) (.inl rfl)
  obtain ⟨j,mj,uj,aj,dj⟩ := pair a d (.inl rfl) (.inr rfl)
  obtain ⟨k,mk,uk,bk,ck⟩ := pair b c (.inr rfl) (.inl rfl)
  obtain ⟨l,ml,ul,bl,dl⟩ := pair b d (.inr rfl) (.inr rfl)
  have no (y : Nat) (my : y ∈ W) (uy : all y) : ¬ Three es a b c d y :=
    fun h => bad ⟨y,List.mem_of_mem_erase my,uy,h⟩
  have ij : i ≠ j := by intro e; subst j; exact no i mi ui (.inl ⟨ai,ci,dj⟩)
  have ik : i ≠ k := by intro e; subst k; exact no i mi ui (.inr (.inr (.inl ⟨ai,bk,ci⟩)))
  have il : i ≠ l := by intro e; subst l; exact no i mi ui (.inl ⟨ai,ci,dl⟩)
  have jk : j ≠ k := by intro e; subst k; exact no j mj uj (.inl ⟨aj,ck,dj⟩)
  have jl : j ≠ l := by intro e; subst l; exact no j mj uj (.inr (.inr (.inr ⟨aj,bl,dj⟩)))
  have kl : k ≠ l := by intro e; subst l; exact no k mk uk (.inr (.inl ⟨bk,ck,dl⟩))
  refine ⟨[i,j,k,l],by simp [ij,ik,il,jk,jl,kl],?_,rfl,?_⟩
  · change [i,j,k,l] ⊆ W
    simp [List.cons_subset,mi,mj,mk,ml]
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ui
    · exact uj
    · exact uk
    · exact ul

/-- Removing each universal vertex produces one witness that must miss
exactly that universal vertex. Along with the four ordinary cliques this
would require as many distinct maximal rows as vertices. -/
private theorem aux (N : Nat) (hn : U.length ≤ N)
    (hd : (a::b::c::d::U).Nodup) (hc : Edges a b c d U es) :
    ∃ y ∈ (a::b::c::d::U), (∀ x ∈ U, path x y es) ∧ Three es a b c d y := by
  induction N using Nat.strongRecOn generalizing U es with
  | ind N ih =>
    obtain ⟨fs,sub,hi,hcf⟩ := restrict hc
    suffices ∃ y ∈ (a::b::c::d::U), (∀ x ∈ U, path x y fs) ∧ Three fs a b c d y by
      obtain ⟨y,hy,hp,ht⟩ := this
      exact ⟨y,hy,fun x hx => pathMono sub (hp x hx),ht.lift (fun _ => pathMono sub)⟩
    apply Classical.byContradiction
    intro bad
    have ne : fs ≠ [] := by
      intro e
      subst fs
      have h := hcf a (by simp) c (by simp)
      simp only [List.nodup_cons,List.mem_cons,not_or] at hd
      have ac : a ≠ c := by grind
      specialize h ac (by grind)
      simp [adj] at h
    obtain ⟨p,hp,lift⟩ := omit_one hi ne
    obtain ⟨F,fd,fsub,flen,fall⟩ := four hd hcf lift bad
    let V := a::b::c::d::U
    have hu : U.Nodup := by
      simp only [List.nodup_cons] at hd
      exact hd.2.2.2.2
    have witness : ∀ u ∈ U, ∃ z ∈ V.erase p, ¬ path u z fs ∧
        ∀ x ∈ U, x ≠ u → path x z fs := by
      intro u hmem
      let R := U.erase u
      have incl : (a::b::c::d::R) ⊆ V := by
        intro j hj
        simp only [V,List.mem_cons] at hj ⊢
        exact hj.imp_right (fun h => h.imp_right (fun h => h.imp_right
          (fun h => h.imp_right (fun h => List.mem_of_mem_erase h))))
      have nd : (a::b::c::d::R).Nodup := by
        simp only [List.nodup_cons,List.mem_cons,not_or] at hd ⊢
        have subR : R ⊆ U := List.erase_subset
        have hdR : R.Nodup := hu.erase u
        grind
      have edge : Edges a b c d R fs := fun x hx y hy => hcf x (incl hx) y (incl hy)
      have smaller : R.length < N := by
        have := List.length_pos_of_mem hmem
        rw [show R = U.erase u from rfl,List.length_erase_of_mem hmem]
        omega
      obtain ⟨y,hy,all,ht⟩ := ih R.length smaller (Nat.le_refl _) nd edge
      obtain ⟨z,hz,hz'⟩ := lift _ (incl hy)
      have rest (x : Nat) (hx : x ∈ U) (e : x ≠ u) : path x z fs :=
        hz' _ (all _ ((List.mem_erase_of_ne e).mpr hx))
      refine ⟨z,hz,?_,rest⟩
      intro pu
      apply bad
      refine ⟨z,List.mem_of_mem_erase hz,?_,ht.lift hz'⟩
      intro x hx
      by_cases e : x = u
      · exact e.symm ▸ pu
      · exact rest x hx e
    obtain ⟨L,ld,lsub,llen,lmiss⟩ := holes hu witness
    have nodup : (F ++ L).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_append]
      refine ⟨fd,ld,?_⟩
      intro x hx y hy e
      subst y
      exact lmiss x hy (fall x hx)
    have subset : (F ++ L) ⊆ V.erase p :=
      fun {_} h => (List.mem_append.mp h).elim (fun h => fsub h) (fun h => lsub h)
    have impossible := nodup.length_le_of_subset subset
    simp only [V,List.length_append,flen,llen,List.length_erase_of_mem hp,List.length_cons] at impossible
    omega

end Matching

/-- A complete graph with at most two disjoint missing pairs has a
row containing all universal vertices and at least three endpoints. -/
theorem matching_clique {a b c d : Nat} {U : List Nat} {es : History}
    (hd : (a::b::c::d::U).Nodup)
    (hc : ∀ x ∈ (a::b::c::d::U), ∀ y ∈ (a::b::c::d::U), x ≠ y →
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
        (x = c ∧ y = d) ∨ (x = d ∧ y = c)) → adj es x y) :
    ∃ y ∈ (a::b::c::d::U), (∀ x ∈ U, path x y es) ∧
      ((path a y es ∧ path c y es ∧ path d y es) ∨
       (path b y es ∧ path c y es ∧ path d y es) ∨
       (path a y es ∧ path b y es ∧ path c y es) ∨
       (path a y es ∧ path b y es ∧ path d y es)) :=
  Matching.aux U.length (Nat.le_refl _) hd hc

theorem matching_bound {a b c d m : Nat} {U V : List Nat} {es : History}
    (hd : (a::b::c::d::U).Nodup)
    (hc : ∀ x ∈ (a::b::c::d::U), ∀ y ∈ (a::b::c::d::U), x ≠ y →
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
        (x = c ∧ y = d) ∨ (x = d ∧ y = c)) → adj es x y)
    (sub : (a::b::c::d::U) ⊆ V) (hr : RowBoundOn V m es) : U.length + 3 ≤ m := by
  obtain ⟨y,hy,hall,ht⟩ := matching_clique hd hc
  obtain ⟨S,hcover,hsize⟩ := hr y (sub hy)
  have su : U ⊆ S := fun {_} h => hcover _ (hall _ h)
  have enough {i j k : Nat} (h : path i y es ∧ path j y es ∧ path k y es)
      (nd : (i::j::k::U).Nodup) : U.length + 3 ≤ m := by
    have ins : (i::j::k::U) ⊆ S := by
      simp [List.cons_subset,hcover _ h.1,hcover _ h.2.1,hcover _ h.2.2,su]
    exact Nat.le_trans (nd.length_le_of_subset ins) hsize
  rcases ht with h | h | h | h <;> apply enough h <;>
    simp only [List.nodup_cons,List.mem_cons,not_or] at hd ⊢ <;> grind

end RA
