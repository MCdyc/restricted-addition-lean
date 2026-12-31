import RestrictedAddition.ReductionGoal
import RestrictedAddition.PadCost

namespace RA.Realize
open Grouped Pair

variable {L R D : List Nat} {es : History} {t δ : Nat}

/-- Keep the transfers whose receiver already has every distinguished label directly. -/
def safePad (es : History) (R : List Nat) (t i : Nat) :=
  if ∀ x ∈ R, (x,i) ∈ es then pad es R t i else 0

def penalty (es : History) (L R : List Nat) (t : Nat) :=
  (L.map fun i => pad es R t i - safePad es R t i).sum

theorem safe_le (es : History) (R : List Nat) (t i : Nat) :
    safePad es R t i ≤ pad es R t i := by
  unfold safePad
  split <;> omega

theorem safe_balance (es : History) (L R : List Nat) (t : Nat) :
    (L.map (safePad es R t)).sum + penalty es L R t = (L.map (pad es R t)).sum := by
  unfold penalty
  rw [← Grouped.sum_plus]
  congr 1
  apply List.map_congr_left
  intro i _
  exact Nat.add_sub_of_le (safe_le es R t i)

theorem safe_realize (w : Setup es L R t) (nd : (D++(R++L)).Nodup)
    (sz : D.length+R.length=t+1) :
    ∃ g : History, inside (D++(R++L)) g ∧ fresh g ∧
      rowOverflow (D++(R++L)) g (t+1) = 0 ∧
      CleanRows g (L++D) ∧ (Gate.Clear es R → Gate.Clear g R) ∧
      g.length + penalty es L R t +
        ((L.map (room es R t)).sum + unitBound R.length R.length) =
        unitBound (D++(R++L)).length (t+1) + (R.map (deg es)).sum := by
  obtain ⟨g,gi,gf,gl,dd,rr,ll,keep,hc,fan⟩ := tail_plus w nd (d:=safePad es R t)
    (fun i _ => Nat.le_trans (safe_le es R t i) (within w sz i))
  have lift (i : Nat) (il : i ∈ L) (x : Nat) (ne : x ≠ i) (p : path x i g) :
      (x,i) ∈ g := by
    rcases ll i il x p with q | ⟨pos,xm⟩
    · exact keep _ (w.hc x i il ne q)
    rcases List.mem_append.mp xm with xr | xd
    · unfold safePad at pos
      split at pos
      · rename_i all
        exact keep _ (all x xr)
      · omega
    · exact fan i il x xd
  refine ⟨g,gi,gf,?_,?_,?_,?_⟩
  · apply no_overflow nd gi
    intro i hi
    rcases List.mem_append.mp hi with hd | old
    · exact ⟨D++R,dd i hd,by simp only [List.length_append,sz,Nat.le_refl]⟩
    obtain ⟨S,cover,size⟩ := w.cap i old
    rcases List.mem_append.mp old with ir | il
    · exact ⟨S,fun x p => cover x (rr i ir x p),size⟩
    by_cases pos : 0 < safePad es R t i
    · let A := (senders i es).filter fun x => decide (x ∈ L)
      refine ⟨(i::A) ++ (R ++ D.take (safePad es R t i)),?_,?_⟩
      · intro x p
        rcases ll i il x p with q | ⟨_,m⟩
        · rcases List.mem_append.mp (source_mem w.hi (List.mem_append_right R il) q) with a | b
          · exact List.mem_append.mpr (.inr (List.mem_append_left _ a))
          apply List.mem_append_left
          by_cases e : x = i
          · simp [e]
          exact List.mem_cons.mpr (.inr (List.mem_filter.mpr
            ⟨mem_senders.mpr (w.hc x i il e q),decide_eq_true b⟩))
        · exact List.mem_append_right _ m
      · have le := safe_le es R t i
        have := addon w (Nat.lt_of_lt_of_le pos le)
        simp only [List.length_append,List.length_cons,List.length_take]
        change ordinary es L i + 1 + _ ≤ _
        omega
    · exact ⟨S,fun x p => cover x ((ll i il x p).resolve_right (fun q => pos q.1)),size⟩
  · intro x i hi ne p
    rcases List.mem_append.mp hi with h | h
    · exact lift i h x ne p
    · exact hc x i h ne p
  · intro cl x hx i hi ne p
    exact keep _ (cl x hx i hi ne (rr i hi x p))
  · have e := degree_sum_on w.nd w.hi
    rw [List.map_append,List.sum_append] at e
    rw [padded_balance (L:=L) sz]
    have := sum_pad w
    have := safe_balance es L R t
    omega

theorem Critical.safe_four (c : Critical es L R t δ) (four : R.length = 4)
    (cl : Gate.Clear es R) (cheap : penalty es L R t < δ) : FourFailure := by
  obtain ⟨D,nd,sz⟩ := chooseD c.setup c.small
  obtain ⟨g,hi,hf,z,hc,clear,count⟩ := safe_realize c.setup nd sz
  have := c.eq
  have loss : Loss (D++(R++L)) g (t+1) := ⟨nd,hi,hf,Nat.zero_lt_succ _,by omega⟩
  have p : (R++(L++D)).Perm (D++(R++L)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm
  exact four_failure_of_clear loss (R:=R) (L:=L++D) ⟨nd,hi,hf,p,hc,clear cl,by omega⟩

end RA.Realize
