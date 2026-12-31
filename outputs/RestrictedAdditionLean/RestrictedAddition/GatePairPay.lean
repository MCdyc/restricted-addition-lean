import RestrictedAddition.Covered

namespace RA.Gate
open Pair Grouped

/-- A cut avoiding both reverse contacts can charge its two marked
    families to a and b even after reserving an outside place for c. -/
theorem pair_pay {es : History} {L : List Nat} {a b c t : Nat}
    {P Q U E D : Pred} {M : Marks}
    (w : Setup es L [a,b,c] t) (m : Allocation es L [a,b,c] t M)
    (cut : Cut es L a b P Q U E D) (avoid : NoSend L es b Q) :
    Tri.slots es L (Y P U) (t-2) + Tri.slots es L (Z P Q U) (t-1) ≤
      takeCount L M a + takeCount L M b := by
  have p : ([c] ++ [a,b]).Perm [a,b,c] := List.perm_append_comm
  have pay := local_cover w m p
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at pay
  refine Nat.le_trans ?_ pay
  have nd : (c::a::b::L).Nodup := (p.append_right L).symm.nodup w.nd
  have base : Loose es L a b :=
    ⟨fun f hf => (w.hi f hf).2.2,w.hf,(List.nodup_cons.mp nd).2,w.ho,w.hc⟩
  obtain ⟨A,an,asub,al,ay⟩ := mark_loose base (Y P U) (t-2)
  obtain ⟨B,bn,bsub,bl,bz⟩ := mark_loose base (Z P Q U) (t-1)
  unfold Tri.slots
  rw [← al,← bl]
  apply Tri.marks_total an asub bn bsub (C:=[]) (by simp) (by simp)
  intro i hi
  have ha : i ∈ A → sends es [a,b] i ≤ 1 ∧ ordinary es L i < t-2 := by
    intro x
    obtain ⟨hy,ny⟩ := ay i x
    refine ⟨?_,ny⟩
    rcases hy with hp | hu
    · by_cases h : (b,i) ∈ es <;> simp [sends,cut.avoidP i hi hp,h]
    · by_cases h : (a,i) ∈ es <;> simp [sends,cut.avoidU i hi hu,h]
  have hb : i ∈ B → sends es [a,b] i = 0 ∧ ordinary es L i < t-1 := by
    intro x
    obtain ⟨hz,nz⟩ := bz i x
    refine ⟨?_,nz⟩
    rcases hz with hq | ⟨hp,hu⟩
    · simp [sends,cut.avoidQ i hi hq,avoid i hi hq]
    · simp [sends,cut.avoidP i hi hp,cut.avoidU i hi hu]
  unfold credit
  rw [show sends es [] i = 0 from rfl]
  by_cases x : i ∈ A <;> by_cases y : i ∈ B <;>
    simp [x,y] at ha hb ⊢ <;> omega

end RA.Gate

