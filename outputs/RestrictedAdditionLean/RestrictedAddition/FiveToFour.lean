import RestrictedAddition.TightReduction

namespace RA
open Grouped Pair Realize Realize.CoreCut

variable {R L V : List Nat} {es : History} {t δ h : Nat}

def ConnectedAfterRemoval (es : History) (L R : List Nat) (h : Nat) :=
  ∀ x ∈ R, ∀ y ∈ R, SameComponent (backbone es L R (h-1)) x y

/-- Here the new witness violates the local inequality. Its exceptional
set in the actual history has exactly four members. The global bound
may still hold on this history. -/
def FourLocalFailure : Prop :=
  ∃ a T B j d, TightLocal a T B j d ∧ B.length = 4 ∧
    (exceptions ((B++T).sum+1) a).Perm B ∧
    (T.map (room a B j)).sum + 6 + d = (B.map (deg a)).sum ∧
    ((0 < indirect a B ∧ d = 1 ∧ totalFlex a T B j + indirect a B ≤ 3) ∨
      (indirect a B = 0 ∧ (induced a B).length ≤ 3 ∧ 5 ≤ j ∧
        a.length ≤ unitBound (B++T).length (j+1) ∧ d ≤ penalty a T B j))

theorem five_to_four_local (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (five : R.length = 5) (fails : ¬LimitedCore es L R h) :
    FourFailure ∨ FourLocalFailure := by
  rcases descend b p hc with yes | ⟨a,T,B,j,d,s,rem,_,dec⟩
  · exact .inl yes
  have less := dec fails
  have big := s.toCritical.four
  have f : B.length = 4 := by omega
  have eq := s.eq
  rw [f,show unitBound 4 4 = 6 by decide] at eq
  refine .inr ⟨a,T,B,j,d,s,f,s.actualRows _ (Quad.labels _),eq,?_⟩
  rcases rem with large | ⟨_,v⟩ | ⟨_,z,small,high,pay,cost,_⟩
  · omega
  · exact .inl v
  have := s.toCritical.pad_balance
  exact .inr ⟨z,small,high,by omega,pay⟩

theorem five_separated (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (five : R.length = 5) (sep : ¬ConnectedAfterRemoval es L R h) :
    FourFailure ∨ FourLocalFailure :=
  five_to_four_local b p hc five (fun u => sep u.1)

theorem five_single_inputs (b : Loss V es h) (p : (R++L).Perm V) (hc : CleanRows es L)
    (five : R.length = 5) (hidden : 0 < indirect es R)
    (one : ∀ x ∈ R, sends es (R.erase x ++ full es L h) x ≤ 1) :
    FourFailure ∨ FourLocalFailure := by
  apply five_to_four_local b p hc five
  intro core
  obtain ⟨x,hx,two⟩ := double_input core hidden (List.nodup_append.mp (p.symm.nodup b.1)).1
  have := one x hx
  omega

theorem overflow_four_connected (nd : V.Nodup) (hi : inside V es) (hf : fresh es) (pos : 0 < h)
    (p : (R++L).Perm V) (hc : CleanRows es L)
    (four : R.length = 4) (sep : ¬ConnectedAfterRemoval es L R h) :
    es.length ≤ unitBound V.length h + rowOverflow V es h :=
  Nat.le_of_not_lt fun bad => sep (four_strong ⟨nd,hi,hf,pos,bad⟩ p hc four)

theorem uniform_one_active {n : Nat} (pos : 0 < h) (hi : inside (List.range n) es)
    (hf : fresh es) (hr : RowBound n h es)
    (p : (R++L).Perm (List.range n)) (hc : CleanRows es L) (sm : R.length ≤ h)
    (one : (active es L R (h-1)).length ≤ 1) : es.length ≤ unitBound n h :=
  Quad.use_rows hi hr (actual_one_bound List.nodup_range hi hf pos p hc sm one)

end RA
