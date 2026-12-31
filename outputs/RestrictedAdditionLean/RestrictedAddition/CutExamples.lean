import RestrictedAddition.CutProof
import RestrictedAddition.FourExamples

namespace RA.FourExamples

/- The partitions below use the same histories as the exact witnesses.
They prove the overflow inequality for every positive threshold. -/
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

theorem cut0 : CutProof 10 (List.range 10) history0 := by
  apply CutProof.split (X:=[0]) (Y:=[1,2,3,4,5,6,7,8,9])
  · apply (List.perm_ext_iff_of_nodup (by decide) List.nodup_range).mpr
    intro x
    simp [List.mem_range]
    omega
  · decide +kernel
  · exact .enough (.inl (by decide +kernel))
  · exact .small (by decide)

theorem cut1 : CutProof 10 (List.range 10) history1 := by
  apply CutProof.split (X:=[0]) (Y:=[1,2,3,4,5,6,7,8,9])
  · apply (List.perm_ext_iff_of_nodup (by decide) List.nodup_range).mpr
    intro x
    simp [List.mem_range]
    omega
  · decide +kernel
  · exact .enough (.inl (by decide +kernel))
  · exact .small (by decide)

theorem cut2 : CutProof 10 (List.range 10) history2 := by
  apply CutProof.split (X:=[1,2,5,6,7,8]) (Y:=[0,3,4,9])
  · apply (List.perm_ext_iff_of_nodup (by decide) List.nodup_range).mpr
    intro x
    simp [List.mem_range]
    omega
  · decide +kernel
  · exact .small (by decide)
  · exact .small (by decide)

theorem cut3 : CutProof 10 (List.range 10) history3 := by
  apply CutProof.split (X:=[2]) (Y:=[0,1,3,4,5,6,7,8,9])
  · apply (List.perm_ext_iff_of_nodup (by decide) List.nodup_range).mpr
    intro x
    simp [List.mem_range]
    omega
  · decide +kernel
  · exact .enough (.inl (by decide +kernel))
  · exact .small (by decide)

theorem cut4 : CutProof 10 (List.range 10) history4 := by
  apply CutProof.enough
  right
  left
  rw [tight4.hidden,tight4.size]
  decide

theorem cut5 : CutProof 10 (List.range 10) history5 := by
  apply CutProof.split (X:=[0,1,2,4,5,6,7,8,9]) (Y:=[3])
  · apply (List.perm_ext_iff_of_nodup (by decide) List.nodup_range).mpr
    intro x
    simp [List.mem_range]
    omega
  · decide +kernel
  · exact .small (by decide)
  · exact .enough (.inl (by decide +kernel))

theorem cut6 : CutProof 10 (List.range 10) history6 := by
  apply CutProof.split (X:=[0,1,2,4,5,6,7,8,9]) (Y:=[3])
  · apply (List.perm_ext_iff_of_nodup (by decide) List.nodup_range).mpr
    intro x
    simp [List.mem_range]
    omega
  · decide +kernel
  · exact .small (by decide)
  · exact .enough (.inl (by decide +kernel))

theorem cut_witness {h : Nat} (bound : h ≤ 6) :
    ∃ es, Tight es h ∧ CutProof 10 (List.range 10) es := by
  have cases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,tight0,cut0⟩
  · exact ⟨_,tight1,cut1⟩
  · exact ⟨_,tight2,cut2⟩
  · exact ⟨_,tight3,cut3⟩
  · exact ⟨_,tight4,cut4⟩
  · exact ⟨_,tight5,cut5⟩
  · exact ⟨_,tight6,cut6⟩

end RA.FourExamples
