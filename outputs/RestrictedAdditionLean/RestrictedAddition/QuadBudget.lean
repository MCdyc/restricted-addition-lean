import RestrictedAddition.QuadFrame
import RestrictedAddition.QuadPay
import RestrictedAddition.QuadRank

namespace RA.Quad.Frame
open Grouped Pair Tri

/-- Adjoin one coordinate only for an indirect label. Its rank cost
then fits the difference between known labels and direct parents. -/
private theorem extend {S : Space} (cl : Closed S) (es : History) (i a : Nat) (v : Vec) :
    ∃ T : Space, Closed T ∧ (∀ x, S x → T x) ∧ (hidden es i a → T v) ∧
      rank T + bit (Parents es a i) ≤ rank S + bit (Knows es a i) := by
  by_cases h : hidden es i a
  · refine ⟨grow S v,grow_closed cl v,fun _ => grow_mem v,fun _ => grow_self cl v,?_⟩
    simpa [Parents,Knows,bit,h.1,h.2] using grow_rank cl v
  · refine ⟨S,cl,fun _ hx => hx,fun p => (h p).elim,?_⟩
    by_cases pa : (i,a) ∈ es
    · simp [Parents,Knows,bit,pa,pathOfEdge pa]
    · have miss : ¬path i a es := fun p => h ⟨p,pa⟩
      simp [Parents,Knows,bit,pa,miss]

private theorem enlarge (f : Frame) (i : Nat) :
    ∃ T : Space, f.covers i T ∧
      (hidden f.es i f.a → T ea) ∧ (hidden f.es i f.b → T eb) ∧
      (hidden f.es i f.c → T ec) ∧ (hidden f.es i f.d → T ed) ∧
      rank T + bit (Parents f.es f.a i) + bit (Parents f.es f.b i) +
        bit (Parents f.es f.c i) + bit (Parents f.es f.d i) ≤
      rank (f.W i) + bit (Knows f.es f.a i) + bit (Knows f.es f.b i) +
        bit (Knows f.es f.c i) + bit (Knows f.es f.d i) := by
  obtain ⟨A,ca,ia,ha,ra⟩ := extend (f.wc i) f.es i f.a ea
  obtain ⟨B,cb,ib,hb,rb⟩ := extend ca f.es i f.b eb
  obtain ⟨C,cc,ic,hc,rc⟩ := extend cb f.es i f.c ec
  obtain ⟨T,ct,it,hd,rd⟩ := extend cc f.es i f.d ed
  exact ⟨T,⟨ct,fun v p => it v (ic v (ib v (ia v p)))⟩,
    fun h => it _ (ic _ (ib _ (ha h))),fun h => it _ (ic _ (hb h)),
    fun h => it _ (hc h),hd,by omega⟩

/-- Once direct labels can be recovered, the four enlarged spaces pay
for all transfers to the distinguished rows. -/
theorem budget (f : Frame) {t : Nat} (w : Setup f.es f.L [f.a,f.b,f.c,f.d] t)
    (caps : sends f.es [f.a,f.b,f.c,f.d] f.a ≤ 0 ∧
      sends f.es [f.a,f.b,f.c,f.d] f.b ≤ 1 ∧
      sends f.es [f.a,f.b,f.c,f.d] f.c ≤ 2 ∧
      sends f.es [f.a,f.b,f.c,f.d] f.d ≤ 3)
    (recover : ∀ i ∈ f.L, ∀ T : Space, f.covers i T →
      (hidden f.es i f.a → T ea) → (hidden f.es i f.b → T eb) →
      (hidden f.es i f.c → T ec) → (hidden f.es i f.d → T ed) → f.known i T) :
    deg f.es f.a + deg f.es f.b + deg f.es f.c + deg f.es f.d ≤
      (f.L.map (room f.es [f.a,f.b,f.c,f.d] t)).sum + 6 := by
  let T : Nat → Space := fun i => Classical.choose (enlarge f i)
  have cv (i : Nat) : f.covers i (T i) := (Classical.choose_spec (enlarge f i)).1
  have kn (i : Nat) (hi : i ∈ f.L) : f.known i (T i) := by
    obtain ⟨h,a,b,c,d,_⟩ := Classical.choose_spec (enlarge f i)
    exact recover i hi _ h a b c d
  refine quad_pay (S:=f.W) (T:=T) w caps f.slots (fun i _ => (cv i).2) ?_ kn ?_
  · intro i hi j hj e
    exact f.safe.edge i hi j hj e (T i) (cv i).1 (cv i).2 (kn i hi)
  · intro i _
    exact (Classical.choose_spec (enlarge f i)).2.2.2.2.2

end RA.Quad.Frame
