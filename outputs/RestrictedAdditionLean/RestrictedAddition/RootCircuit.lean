import RestrictedAddition.RootOverflow

namespace RA.General
open Grouped Pair Gate

variable {V R D L : List Nat} {es : History} {x y h t δ : Nat}

/-- An unused pair must have a contact with an ordinary root after
the transfer from this root. This same root cannot pass all its earlier
labels to the other endpoint or any one point of its ordinary cone. -/
def MissedRoot (es : History) (L : List Nat) (x y : Nat) : Prop :=
  ∃ p ∈ L, ∃ u v : History, es = u ++ (p,y)::v ∧
    (∃ i ∈ L, Root es L y p i ∧ (x,i) ∈ v) ∧
    ¬Cargo es L y (fun j => j=p) (Knows es x) ∧
    (∀ z ∈ L, Zone es L x z → ¬Cargo es L y (fun j => j=p) (Knows es z)) ∧
    ¬Zone es L x p

theorem missed_root (base : Loose es L y x) (np : ¬path x y es)
    (bad : ¬Handles es L y x) : MissedRoot es L x y := by
  have fail : ∃ p ∈ L, (p,y) ∈ es ∧ (∃ i ∈ L, Root es L y p i ∧ (x,i) ∈ es) ∧
      ¬Cargo es L y (fun j => j=p) (Knows es x) ∧
      (∀ z ∈ L, Zone es L x z → ¬Cargo es L y (fun j => j=p) (Knows es z)) := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro p hp pe
    apply Classical.byContradiction
    intro wrong
    refine no ⟨p,hp,pe,?_,fun a => wrong (.inl (.inl a)),
      fun z hz area c => wrong (.inl (.inr ⟨z,hz,area,c⟩))⟩
    exact Classical.byContradiction fun n =>
      wrong (.inr fun i hi r e => n ⟨i,hi,r,e⟩)
  obtain ⟨p,hp,_,⟨i,hi,r,e⟩,a,b⟩ := fail
  obtain ⟨u,v,j,eq,_,jp,z,hz,cone,edge⟩ := area_cross_loose base np hi r e
  change j = p at jp
  subst j
  refine ⟨p,hp,u,v,eq,⟨z,hz,cone,edge⟩,a,b,?_⟩
  intro zone
  apply b p hp zone
  rintro q _ rfl l s split i' _ pth
  unfold Knows
  rw [split]
  exact pathMono (List.sublist_append_left _ _) pth

/-- Schedule a remaining set D in the last |D| positions, with the
corresponding credit for internal distinguished inputs. -/
private def TailOrder (es : History) (L R D : List Nat) : Prop :=
  ∃ W : List Nat, W.Perm D ∧
    (∀ v ∈ W, sends es R v ≤ R.length - D.length + W.idxOf v) ∧
    ∀ u ∈ W, ∀ v ∈ W, W.idxOf u < W.idxOf v → Handles es L u v

/-- A subset that remains blocked even after putting every other
distinguished row first. -/
def Blocked (es : History) (L R D : List Nat) : Prop :=
  D.Nodup ∧ D ⊆ R ∧ D ≠ [] ∧ ∀ x ∈ D,
    sends es R x ≤ R.length - D.length → ∃ y ∈ D, x ≠ y ∧ ¬Handles es L x y

private theorem prepend (dn : D.Nodup) (ds : D ⊆ R) (hx : x ∈ D)
    (cap : sends es R x ≤ R.length - D.length)
    (first : ∀ y ∈ D, x ≠ y → Handles es L x y)
    (tail : TailOrder es L R (D.erase x)) : TailOrder es L R D := by
  obtain ⟨W,p,lim,links⟩ := tail
  have pw : (x::W).Perm D := List.cons_perm_iff_perm_erase.mpr ⟨hx,p⟩
  have ne (y) (hy : y ∈ W) : x ≠ y := fun e => dn.not_mem_erase (e.symm ▸ p.subset hy)
  refine ⟨x::W,pw,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · simp [cap]
    have a := lim v m
    have size := dn.length_le_of_subset ds
    have pos := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at a
    simp only [List.idxOf_cons,beq_iff_eq,ite_eq_right (ne v m)]
    omega
  intro u hu v hv lt
  have uv : u ≠ v := by rintro rfl; omega
  rcases List.mem_cons.mp hu with rfl|m
  · exact first _ (pw.subset hv) uv
  rcases List.mem_cons.mp hv with rfl|n
  · simp at lt
  apply links _ m _ n
  simpa [List.idxOf_cons,ne _ m,ne _ n] using lt

theorem blocked_of_failure (nd : R.Nodup)
    (no : ∀ W : List Nat, W.Perm R → ¬RootOrder es L W) :
    ∃ D, Blocked es L R D := by
  have fail : ¬TailOrder es L R R := by
    rintro ⟨W,p,cap,links⟩
    refine no _ p ⟨?_,links⟩
    intro v hv
    have eq : sends es W v = sends es R v := (p.filter _).length_eq
    rw [eq]
    simpa using cap v hv
  obtain ⟨_,⟨D,rfl,dn,ds,bad⟩,mini⟩ := least_of_example
    (fun k => ∃ D : List Nat, D.length = k ∧ D.Nodup ∧ D ⊆ R ∧ ¬TailOrder es L R D)
    ⟨_,R,rfl,nd,List.Subset.refl _,fail⟩
  refine ⟨D,dn,ds,?_,?_⟩
  · rintro rfl
    exact bad ⟨[],.refl _,by simp,by simp⟩
  intro v hv cap
  apply Classical.byContradiction
  intro out
  apply bad
  apply prepend dn ds hv cap
  · intro y hy ne
    exact Classical.byContradiction fun n => out ⟨y,hy,ne,n⟩
  apply Classical.byContradiction
  intro n
  have lt : (D.erase v).length < D.length := by
    rw [List.length_erase_of_mem hv]
    have := List.length_pos_of_mem hv
    omega
  exact mini _ lt ⟨_,rfl,dn.erase _,List.Subset.trans List.erase_subset ds,n⟩

theorem blocked_of_critical (c : Realize.Critical es L R t δ) :
    ∃ D, Blocked es L R D :=
  blocked_of_failure (List.nodup_append.mp c.setup.nd).1 (fun _ pm => RootOrder.impossible c pm)

theorem blocked_of_loss (b : Loss V es h) (pm : (R++L).Perm V) (hc : CleanRows es L) :
    ∃ D, Blocked es L R D :=
  blocked_of_failure (List.nodup_append.mp (pm.symm.nodup b.1)).1 (fun _ p ord =>
    Nat.not_le_of_lt b.2.2.2.2 (RootOrder.overflow b.1 b.2.1 b.2.2.1 b.2.2.2.1
      ((p.append_right L).trans pm) hc ord))


theorem Blocked.source (c : Blocked es L R D) (nd : R.Nodup) (hy : y ∈ D)
    (src : ∀ x ∈ D, (x,y) ∉ es) : ∃ x ∈ D, y ≠ x ∧ ¬Handles es L y x := by
  apply c.2.2.2 y hy
  let A := R.filter (fun i => decide ((i,y) ∈ es))
  have en : (D++A).Nodup := by
    refine List.nodup_append.mpr ⟨c.1,nd.filter _,?_⟩
    rintro a ha b hb rfl
    exact src _ ha (of_decide_eq_true (List.mem_filter.mp hb).2)
  have sub : D++A ⊆ R := List.append_subset.mpr ⟨c.2.1,fun _ m => (List.mem_filter.mp m).1⟩
  have n := en.length_le_of_subset sub
  rw [List.length_append] at n
  change A.length ≤ _
  omega

theorem Blocked.clear (c : Blocked es L R D) (w : Setup es L R t) (cl : Clear es D) :
    3 ≤ D.length ∧ ∃ x ∈ D, ∃ y ∈ D, (∀ z ∈ D, (z,y) ∉ es) ∧
      ¬path x y es ∧ ¬path y x es ∧ Strong es L x y ∧ ¬Handles es L y x ∧
      Gap es L x y ∧ MissedRoot es L x y := by
  obtain ⟨y,hy,src⟩ := source_of_direct w.hi w.hf (S:=fun i => i ∈ D)
    (fun a b ha hb => cl a ha b hb) (List.exists_mem_of_ne_nil _ c.2.2.1)
  have nd := (List.nodup_append.mp w.nd).1
  obtain ⟨x,hx,ne,bad⟩ := c.source nd hy src
  have xy := Outer.loose w (c.2.1 hx) (c.2.1 hy) ne.symm
  have yx := Outer.loose w (c.2.1 hy) (c.2.1 hx) ne
  have np : ¬path x y es := fun p => src _ hx (cl x hx y hy ne.symm p)
  have no : ¬Points es L y x := fun p => bad
    (handles_of_strong ((strong_clear cl hy hx ne).mpr p))
  have s : Strong es L x y :=
    (strong_clear cl hx hy ne.symm).mpr ((points_total xy yx).resolve_right no)
  have nrev : ¬path y x es := by
    obtain ⟨_,link,_⟩ := s
    exact fun p => link.rev (cl y hy x hx ne p)
  have f : Forces (Strong es L) x y := ⟨ne.symm,fun a => bad (handles_of_strong a)⟩
  refine ⟨?_,x,hx,y,hy,src,np,nrev,s,bad,gap_forces yx f np,missed_root yx np bad⟩
  have third : ∃ z ∈ D, x ≠ z ∧ y ≠ z := by
    by_cases xs : ∀ z ∈ D, (z,x) ∉ es
    · obtain ⟨z,hz,xz,fail⟩ := c.source nd hx xs
      exact ⟨z,hz,xz,fun eq => fail (eq ▸ handles_of_strong s)⟩
    apply Classical.byContradiction
    intro impossible
    apply xs
    intro z hz edge
    exact impossible ⟨z,hz,(w.hi _ edge).2.2.symm,fun eq => nrev (pathOfEdge (eq.symm ▸ edge))⟩
  obtain ⟨z,hz,xz,yz⟩ := third
  have dist : [x,y,z].Nodup := by simp [ne.symm,xz,yz]
  exact dist.length_le_of_subset (by simp [hx,hy,hz])

theorem critical_missed (c : Realize.Critical es L R t δ) (cl : Clear es R) :
    ∃ x ∈ R, ∃ y ∈ R, ¬path x y es ∧ ¬path y x es ∧ MissedRoot es L x y := by
  obtain ⟨D,b⟩ := blocked_of_critical c
  have sub := b.2.1
  obtain ⟨_,x,hx,y,hy,_,f,g,_,_,_,m⟩ :=
    b.clear c.setup (fun a ha d hd => cl a (sub ha) d (sub hd))
  exact ⟨x,sub hx,y,sub hy,f,g,m⟩


theorem missed_perm {T : List Nat} (pm : T.Perm L) (m : MissedRoot es T x y) :
    MissedRoot es L x y := by
  have area (v : Nat) (I : Pred) : Area es T v I = Area es L v I := by
    funext i
    change (∃ l s p, es = l ++ (p,v)::s ∧ p ∈ T ∧ I p ∧ Back (induced s T) p i) =
      (∃ l s p, es = l ++ (p,v)::s ∧ p ∈ L ∧ I p ∧ Back (induced s L) p i)
    simp only [induced,pm.mem_iff]
  simpa only [MissedRoot,Root,Zone,Cargo,area,pm.mem_iff] using m

theorem loss_missed (b : Loss V es h) (pm : (R++L).Perm V)
    (hc : CleanRows es L) (cl : Clear es R) :
    ∃ x ∈ R, ∃ y ∈ R, ¬path x y es ∧ ¬path y x es ∧ MissedRoot es L x y := by
  obtain ⟨T,u,ord⟩ := direct_order (W:=L) b.2.1 b.2.2.1 (fun x y _ h => hc x y h)
    (List.nodup_append.mp (pm.symm.nodup b.1)).2.1
  have eq := (u.append_left R).trans pm
  have ct : CleanRows es T := fun x y h => hc x y (u.subset h)
  have setup : Setup es T R V.length :=
    ⟨fun e he => ⟨eq.symm.subset (b.2.1 e he).1,eq.symm.subset (b.2.1 e he).2.1,
      (b.2.1 e he).2.2⟩,b.2.2.1,eq.symm.nodup b.1,ord,ct,
      fun _ m => ⟨V,fun _ p => source_mem b.2.1 (eq.subset m) p,Nat.le_succ _⟩⟩
  obtain ⟨D,a⟩ := blocked_of_loss b eq ct
  have sub := a.2.1
  obtain ⟨_,x,hx,y,hy,_,f,g,_,_,_,m⟩ :=
    a.clear setup (fun i hi j hj => cl i (sub hi) j (sub hj))
  exact ⟨x,sub hx,y,sub hy,f,g,missed_perm u m⟩

theorem overflow_of_no_missed (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows es L) (cl : Clear es R)
    (test : ∀ x ∈ R, ∀ y ∈ R, ¬path x y es → ¬path y x es → ¬MissedRoot es L x y) :
    es.length ≤ unitBound V.length h + rowOverflow V es h := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨x,hx,y,hy,n,m,f⟩ := loss_missed ⟨nd,hi,hf,pos,bad⟩ p hc cl
  exact test x hx y hy n m f

end RA.General
