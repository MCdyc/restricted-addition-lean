import RestrictedAddition.EarlyScore
import RestrictedAddition.EarlyBasic
import RestrictedAddition.EarlyTime
import RestrictedAddition.EarlyWitness
import RestrictedAddition.EarlyRich
import RestrictedAddition.EarlyDisjoint
import RestrictedAddition.EarlyContain
import RestrictedAddition.EarlyEnd

namespace RA.Early
open Gate Pair Grouped

variable {es ab bc ca : History} {L : List Nat} {a b c t : Nat}

theorem times (d : Data es L a b c t ab bc ca) (k : Basic es L a b c t) :
    Times es L a b c t ab bc ca :=
  ⟨la d k,lb d k,lc d k,passB d k,passC d k,passA d k,before d k,
    wtB d k (lb d k),wtC d k (lc d k),lateB d k,lateC d k⟩

/-- The first high vertices of the B- and C-zones force successive
witnesses. Their ordering eliminates common high vertices, then
forces all indirect ordinary labels of C into the A budget. -/
theorem impossible (d : Data es L a b c t ab bc ca) : False := by
  have s := score d
  have k := basic d s
  have m := times d k
  obtain ⟨u,rb⟩ := rich (v:=b) d s k (by simp) s.jb (by rw [s.pb]; omega)
  obtain ⟨v,rc⟩ := rich (v:=c) d s k (by simp) s.jc s.pc
  have bc0 := disBC d s k rb rc
  obtain ⟨y,hy,yb,yh,db⟩ := m.wtB u rb
  obtain ⟨z,hz,zc,zh,dc⟩ := m.wtC v rc
  have yu := rb.min y hy yh
  have zv := rc.min z hz zh
  have yc : D es c y :=
    (m.passB y hy yb).resolve_left fun x => bc0 y hy yh ⟨x,yh.2⟩
  have yv := rc.earlier y hy (.inr yc)
  have uv := Nat.lt_of_le_of_lt yu yv
  have earlyA : ∀ i ∈ L, (i,a) ∈ ab → rank L i < rank L v := by
    intro i hi ia
    obtain ⟨j,hj,jb,ij⟩ := m.before i hi ia
    apply Nat.lt_of_le_of_lt ij
    have zj : Zone es L b j := by
      obtain ⟨x,last,cut,_⟩ := d.r.tab
      exact area_parents hj trivial (by rw [cut]; exact List.mem_append.mpr (.inl jb))
    by_cases low : Low es L t j
    · have marked : M es L t b j := ⟨low,k.avoid b (by simp) j hj zj⟩
      exact Nat.lt_trans (rb.earlier j hj (.inl marked)) uv
    have high := Nat.lt_of_not_ge low
    have ind := (m.passB j hj jb).resolve_left fun x => bc0 j hj ⟨zj,high⟩ ⟨x,high⟩
    exact rc.earlier j hj (.inr ind)
  have ac0 := disAC d s k rb rc m.la earlyA
  have za : D es a z :=
    (m.passC z hz zc).resolve_left fun x => ac0 z hz ⟨x,zh.2⟩ zh
  have ab0 := disAB d s k rb rc hz za zv uv (fun x => bc0 z hz x zh)
  have ya : D es a y := (dc y hy yc).resolve_left fun x => ab0 y hy ⟨x,yh.2⟩ yh
  have transfer := contain d s k m rb rc hy hz yu yv zv ya za earlyA ab0 dc
  exact final_count d s k m rb rc uv db transfer bc0 ac0

theorem early_missing : EarlyMissing := by
  intro es L a b c t ab bc ca r miss lt
  exact (impossible ⟨r,miss,lt⟩).elim

end RA.Early

namespace RA

theorem three_bound : Gate.ThreeBound :=
  three_iff_early_missing.mpr Early.early_missing

end RA
