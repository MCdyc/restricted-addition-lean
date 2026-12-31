import RestrictedAddition.GeneralSpace

namespace RA.General
open Pair Gate Grouped Tri

variable {R : List Nat} {S : Space}

def grow (S : Space) (v : Vec) : Space := fun x => ∃ u, S u ∧ ∃ q, x = plus u (sm q v)

theorem grow_mem {x : Vec} (v : Vec) (hx : S x) : grow S v x :=
  ⟨x,hx,0,by funext i; simp [plus,sm,Rat.add_zero]⟩

theorem grow_self (cl : Closed R S) (v : Vec) : grow S v v :=
  ⟨_,cl.zero,1,by funext i; simp [plus,sm,Rat.zero_add]⟩

theorem grow_closed (cl : Closed R S) (v : Vec) : Closed R (grow S v) := by
  refine ⟨fun z => grow_mem v (cl.vanish z),?_,?_⟩
  · rintro _ _ ⟨x,hx,q,rfl⟩ ⟨y,hy,r,rfl⟩
    exact ⟨_,cl.add hx hy,q+r,by funext i; simp only [sm,plus]; grind⟩
  · rintro q _ ⟨x,hx,r,rfl⟩
    exact ⟨_,cl.scale q hx,q*r,by funext i; simp only [sm,plus]; grind⟩

/-- A newly attained low degree can eliminate the adjoined vector from
    a higher degree representative without changing its degree. -/
private theorem old_pivot {v : Vec} {k n : Nat} (cl : Closed R S)
    (lo : Pivot (grow S v) k) (new : ¬Pivot S k) (lt : k < n)
    (hi : Pivot (grow S v) n) : Pivot S n := by
  obtain ⟨x,⟨u,hu,q,ex⟩,dx⟩ := lo
  obtain ⟨y,⟨w,hw,r,ey⟩,dy⟩ := hi
  have nz : q ≠ 0 := by
    intro h
    have e : x = u := by rw [ex,h]; funext i; simp [plus,sm,Rat.add_zero]
    exact new ⟨x,e.symm ▸ hu,dx⟩
  refine ⟨_,?_,(dy.scale nz).lower dx lt (-r)⟩
  have eq : plus (sm q y) (sm (-r) x) = plus (sm q w) (sm (-r) u) := by
    rw [ex,ey]
    funext i
    simp only [sm,plus]
    grind
  rw [eq]
  exact cl.add (cl.scale q hw) (cl.scale (-r) hu)

private theorem bit_sum_le {A : List Nat} {p q : Nat → Prop} (le : ∀ i ∈ A, p i → q i) :
    (A.map (fun i => bit (p i))).sum ≤ (A.map (fun i => bit (q i))).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp le
    have front : bit (p a) ≤ bit (q a) := by unfold bit; grind
    have rest := ih tail
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem bit_sum_one {A : List Nat} {p q : Nat → Prop} (nd : A.Nodup)
    (atMost : ∀ i ∈ A, ∀ j ∈ A, p i → ¬q i → p j → ¬q j → i = j) :
    (A.map (fun i => bit (p i))).sum ≤ (A.map (fun i => bit (q i))).sum + 1 := by
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    by_cases h : p a ∧ ¬q a
    · have rest := bit_sum_le (A:=A) (p:=p) (q:=q) (by
        intro i hi hp
        apply Classical.byContradiction
        intro hn
        have eq := atMost a List.mem_cons_self i (List.mem_cons_of_mem _ hi) h.1 h.2 hp hn
        exact na (eq.symm ▸ hi))
      have front : bit (p a) ≤ bit (q a) + 1 := by unfold bit; grind
      omega
    · have rest := ih nd (fun i hi j hj =>
        atMost i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      have front : bit (p a) ≤ bit (q a) := by unfold bit; grind
      omega

theorem grow_rank (nd : R.Nodup) (cl : Closed R S) (v : Vec) :
    rank R (grow S v) ≤ rank R S + 1 := by
  apply bit_sum_one (p:=fun a => Pivot (grow S v) (R.idxOf a))
    (q:=fun a => Pivot S (R.idxOf a)) nd
  intro i hi j hj pi ni pj nj
  apply idx_eq hi hj
  have left : ¬ R.idxOf i < R.idxOf j := fun lt => nj (old_pivot cl pi ni lt pj)
  have right : ¬ R.idxOf j < R.idxOf i := fun lt => ni (old_pivot cl pj nj lt pi)
  omega

private theorem extend (nd : R.Nodup) (cl : Closed R S) (es : History) (i a : Nat) :
    ∃ T : Space, Closed R T ∧ (∀ x, S x → T x) ∧ (hidden es i a → T (unit R a)) ∧
      rank R T + bit (Parents es a i) ≤ rank R S + bit (Knows es a i) := by
  by_cases h : hidden es i a
  · let v := unit R a
    refine ⟨grow S v,grow_closed cl v,fun _ => grow_mem v,fun _ => grow_self cl v,?_⟩
    simpa [Parents,Knows,bit,h.1,h.2] using grow_rank nd cl v
  · refine ⟨S,cl,fun _ hx => hx,fun p => (h p).elim,?_⟩
    by_cases pa : (i,a) ∈ es
    · simp [Parents,Knows,bit,pa,pathOfEdge pa]
    · have miss : ¬path i a es := fun p => h ⟨p,pa⟩
      simp [Parents,Knows,bit,pa,miss]

private theorem extend_many (nd : R.Nodup) (cl : Closed R S) (es : History) (i : Nat)
    (A : List Nat) :
    ∃ T : Space, Closed R T ∧ (∀ x, S x → T x) ∧ (∀ a ∈ A, hidden es i a → T (unit R a)) ∧
      rank R T + (A.map (fun a => bit (Parents es a i))).sum ≤
      rank R S + (A.map (fun a => bit (Knows es a i))).sum := by
  induction A generalizing S with
  | nil => exact ⟨S,cl,fun _ h => h,by simp,by simp⟩
  | cons a A ih =>
    obtain ⟨U,cu,sub,add,cap⟩ := extend nd cl es i a
    obtain ⟨T,ct,sup,rest,bound⟩ := ih cu
    refine ⟨T,ct,fun x hx => sup _ (sub x hx),?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | m
      · exact fun h => sup _ (add h)
      · exact rest _ m
    · simp only [List.map_cons,List.sum_cons]
      omega

/-- Adjoin the missing units. Each one costs at most a single new
    polynomial degree, paid for by an indirect label. -/
theorem enlarge (nd : R.Nodup) (cl : Closed R S) (es : History) (i : Nat) :
    ∃ T : Space, Closed R T ∧ (∀ x, S x → T x) ∧ (∀ a ∈ R, hidden es i a → T (unit R a)) ∧
      rank R T + (R.map (fun a => Tri.bit (Parents es a i))).sum ≤
      rank R S + (R.map (fun a => Tri.bit (Knows es a i))).sum :=
  extend_many nd cl es i R

end RA.General
