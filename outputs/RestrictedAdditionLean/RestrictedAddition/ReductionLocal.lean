import RestrictedAddition.SafePadding
import RestrictedAddition.PadGap

namespace RA
open Grouped Pair

variable {V L R : List Nat} {es : History} {h n t δ : Nat}

theorem uniform_compatible (hi : inside (List.range n) es) (hf : fresh es) (pos : 0 < h)
    (hr : RowBound n h es) (p : (R++L).Perm (List.range n)) (hc : CleanRows es L)
    (links : General.Compatible es L R) : es.length ≤ unitBound n h :=
  Quad.use_rows hi hr (General.overflow List.nodup_range hi hf pos p hc links)

namespace Realize

theorem Critical.le_actual (c : Critical es L R t δ) {f : History}
    (loss : Loss V f h) (sub : V ⊆ List.range n) :
    R.length ≤ (exceptions n f).length := by
  obtain ⟨T,p,hc⟩ := split_exceptions loss.1 sub loss.2.1
  obtain ⟨g,U,j,w,sm,bad⟩ := project loss p hc
  exact Nat.le_of_not_lt fun lt => bad (c.mini w sm lt)

theorem Critical.direct_four (c : Critical es L R t δ) (four : R.length = 4)
    (cl : Gate.Clear es R) (cheap : (L.map (pad es R t)).sum <
      unitBound (t+1-R.length) (t+1-R.length) + δ) : FourFailure := by
  have := c.pad_balance
  have z := no_overflow c.setup.nd c.setup.hi c.setup.cap
  have loss : Loss (R++L) es (t+1) :=
    ⟨c.setup.nd,c.setup.hi,c.setup.hf,Nat.zero_lt_succ _,by omega⟩
  exact four_failure_of_clear loss (R:=R) (L:=L)
    ⟨c.setup.nd,c.setup.hi,c.setup.hf,.refl _,c.setup.hc,cl,by omega⟩

theorem penalty_witness (p : 0 < penalty es L R t) :
    ∃ i ∈ L, 0 < pad es R t i ∧ ∃ x ∈ R, (x,i) ∉ es := by
  apply Classical.byContradiction
  intro no
  have eq : L.map (fun i => pad es R t i - safePad es R t i) =
      L.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i hi
    by_cases pos : 0 < pad es R t i
    · have prev : ∀ x ∈ R, (x,i) ∈ es := by
        intro x hx
        exact Classical.byContradiction fun ne => no ⟨i,hi,pos,x,hx,ne⟩
      unfold safePad
      rw [ite_eq_left prev,Nat.sub_self]
    omega
  simp [penalty,eq,List.map_const',List.sum_replicate_nat] at p

/-- These are distinguished rows of a local model. They need not be exactly
the exceptional rows of its unpadded history. -/
def Residual (es : History) (L R : List Nat) (t δ : Nat) : Prop :=
  5 ≤ R.length ∨
  (R.length = 4 ∧ 0 < indirect es R ∧ δ = 1 ∧ totalFlex es L R t + indirect es R ≤ 3) ∨
  (R.length = 4 ∧ indirect es R = 0 ∧ (induced es R).length ≤ 3 ∧ 5 ≤ t ∧
    δ ≤ penalty es L R t ∧
    unitBound (t+1-R.length) (t+1-R.length) + δ ≤ (L.map (pad es R t)).sum ∧
    (∃ i ∈ L, 0 < pad es R t i ∧ ∃ j ∈ L, L.idxOf j < L.idxOf i ∧ (j,i) ∉ es) ∧
    ∃ i ∈ L, 0 < pad es R t i ∧ (∃ x ∈ R, (x,i) ∉ es) ∧
      δ ≤ ((L.erase i).filter
        (fun j => decide ((i,j) ∈ es ∧ t < ordinary es L j + R.length))).length)

theorem Critical.residual (c : Critical es L R t δ) (no : ¬FourFailure) :
    Residual es L R t δ := by
  have big := c.four
  by_cases f : R.length = 4
  · right
    by_cases z : indirect es R = 0
    · right
      have cl := Quad.clear_zero z
      have p := Nat.le_of_not_lt fun lt => no (c.safe_four f cl lt)
      have s := Nat.le_of_not_lt fun lt => no (c.direct_four f cl lt)
      obtain ⟨i,hi,extra,abs⟩ := penalty_witness (Nat.lt_of_lt_of_le c.pos p)
      have := addon c.setup extra
      have bal := c.pad_balance
      have gap := c.pad_gap (by omega)
      exact ⟨f,z,c.few f cl,by omega,p,s,gap,i,hi,extra,abs,pad_targets c.setup c.miniL c.eq hi extra⟩
    · left
      have b := c.global
      have := c.pos
      rw [f,show unitBound 4 4 = 6 by decide] at b
      exact ⟨f,by omega,by omega,by omega⟩
  · left; omega

end Realize
end RA
