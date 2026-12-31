import RestrictedAddition.GatePass
import RestrictedAddition.GateMask

namespace RA.Gate
open Pair Grouped
open Tour (Mask Out known le)

variable {es ab ac bc : History} {L : List Nat} {a b c t : Nat}

/-- A direct edge into a cone starts in it or carries all the
    information guaranteed for this cone's boundary. -/
private theorem supplied {A F : Pred} {i j : Nat}
    (hi : i ∈ L) (hj : j ∈ L) (e : (i,j) ∈ es)
    (ext : ∀ i ∈ L, Ext L es A i → F i) (aj : A j) : A i ∨ F i := by
  by_cases h : A i
  · exact .inl h
  · exact .inr (ext i hi ⟨h,j,hj,aj,e⟩)

private theorem reaches_self {I : Pred} (lab : Loose es L a b) :
    ∀ i ∈ L, Ext L es (Area es L a I) i → path i a es := by
  have h : Cargo es L a I (fun _ => True) := fun _ _ _ _ _ _ _ _ _ => trivial
  exact fun i hi he => ((control lab h).2 i hi he).1

/-- For the first receiver, both cuts carry the initial family of
    parents. Only the later cut carries the intermediate family. -/
theorem build_control {R D : List Nat} (w : Setup es L R t) (p : (D++[a,b,c]).Perm R)
    (e : Link es L a b ab) (f : Link es L a c ac)
    (g : Link es L b c bc)
    (early : Bool) (eb : Cargo es L a (Parents ab a) (ToB es L b c bc early))
    (ok : ¬path c a es ∨ path b a es ∨ path c b es ∨ List.IsPrefix ab ac ∨ early = true ∨
      NoSend L es c (Area es L a (fun i => (i,a) ∈ ab ∧ (i,a) ∉ ac))) :
    ∃ m S, Certificate es L a b c m S := by
  classical
  obtain ⟨lab,lac,lbc,lcb⟩ := Tour.loose_triple w p
  have lca : Loose es L c a :=
    ⟨lac.hi,lac.hf,(List.Perm.swap c a L).nodup lac.nd,lac.ho,lac.hc⟩
  have ec := toC lac lca f
  let first := decide (List.IsPrefix ab ac)
  let I : Pred := fun i => (i,a) ∈ ab ∧ (i,a) ∈ ac
  let H : Pred := fun i => if first then (i,a) ∉ ab ∧ (i,a) ∈ ac else (i,a) ∈ ab ∧ (i,a) ∉ ac
  let N : Pred := fun i => (i,a) ∉ ab ∧ (i,a) ∉ ac
  let P := Area es L a I
  let Q := Area es L a H
  let R := Area es L a N
  let U := Early es L b bc
  let V := Late es L b bc
  let W := Zone es L c
  let Y := ToB es L b c bc early
  let Z := ToC es L c
  let T : Pred := fun i => if first then Z i else Y i
  have parts (i : Nat) : I i ∨ H i ∨ N i := by
    by_cases h : List.IsPrefix ab ac
    · have sub : (i,a) ∈ ab → (i,a) ∈ ac := fun hi => h.subset hi
      simp [I,H,N,first,h]
      grind
    · have sub : (i,a) ∈ ac → (i,a) ∈ ab :=
        fun hi => ((List.prefix_or_prefix_of_prefix e.pre f.pre).resolve_left h).subset hi
      simp [I,H,N,first,h]
      grind
  have cp : Control es L a I (fun i => Y i ∧ Z i) := by
    apply control lab
    intro p hp sel u v eq i hi ip
    exact ⟨eb p hp sel.1 u v eq i hi ip,ec p hp sel.2 u v eq i hi ip⟩
  have cq : Control es L a H T := by
    apply control lab
    intro p hp sel u v eq i hi ip
    by_cases z : first = true
    · rw [show T i = Z i by simp [T,z]]
      simp only [H,ite_eq_left z] at sel
      exact ec p hp sel.2 u v eq i hi ip
    · rw [show T i = Y i by simp [T,z]]
      simp only [H,ite_eq_right z] at sel
      exact eb p hp sel.1 u v eq i hi ip
  have cu := control lbc (toC lbc lcb g)
  let m : Mode := ⟨first,reaches b a es,reaches c a es,reaches c b es,early⟩
  let S : Nat → Mask := fun i =>
    ⟨decide (P i),decide (Q i),decide (R i),decide (U i),decide (V i),decide (W i)⟩
  have sp (i : Nat) : (S i).p = true ↔ P i := by simp [S]
  have sq (i : Nat) : (S i).q = true ↔ Q i := by simp [S]
  have sr (i : Nat) : (S i).r = true ↔ R i := by simp [S]
  have su (i : Nat) : (S i).u = true ↔ U i := by simp [S]
  have sv (i : Nat) : (S i).v = true ↔ V i := by simp [S]
  have sw (i : Nat) : (S i).w = true ↔ W i := by simp [S]
  have sc (i : Nat) : sendsC (S i) (known es a b c i) = true ↔ Z i := by
    simp only [sendsC,Bool.or_eq_true,sw,known,reaches_spec]
    rfl
  have sb (i : Nat) : sendsB m (S i) (known es a b c i) = true ↔ Y i := by
    simp only [sendsB,Bool.ite_eq_true_distrib,Bool.or_eq_true,Bool.and_eq_true,sc,su,sv]
    simp only [known,reaches_spec]
    rfl
  have ep (i : Nat) : earlyP m (S i) (known es a b c i) = true ↔ path i a es ∧ Y i ∧ Z i := by
    simp only [earlyP,Bool.and_eq_true,sc,sb,and_assoc]
    simp only [known,reaches_spec]
  have eq (i : Nat) : earlyQ m (S i) (known es a b c i) = true ↔ path i a es ∧ T i := by
    simp only [earlyQ,Bool.and_eq_true,Bool.ite_eq_true_distrib,sc,sb]
    simp only [known,reaches_spec]
    rfl
  refine ⟨m,S,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro i hi edge
    simp only [pa,Bool.or_eq_true,Bool.and_eq_true,sp,sq,sr,ep,eq,or_assoc]
    simp only [known,reaches_spec]
    rcases parts i with h | h | h
    · exact .inl (cp.1 i hi edge h)
    · exact .inr (.inl (cq.1 i hi edge h))
    · exact .inr (.inr ⟨area_parents hi h edge,pathOfEdge edge⟩)
  · intro i hi edge
    simp only [pb,Bool.or_eq_true,Bool.and_eq_true,su,sv,sc,and_assoc]
    simp only [known,reaches_spec]
    by_cases earlyB : (i,b) ∈ bc
    · exact .inl (cu.1 i hi edge earlyB)
    · exact .inr ⟨area_parents hi earlyB edge,pathOfEdge edge⟩
  · intro i hi edge
    simp only [pc,Bool.and_eq_true,sw,known,reaches_spec]
    exact ⟨area_parents hi trivial edge,pathOfEdge edge⟩
  · intro i hi j hj edge
    simp only [le,more,Bool.or_eq_true,Bool.and_eq_true,sp,sq,sr,su,sv,sw,ep,eq,sc]
    simp only [known,reaches_spec]
    exact ⟨supplied hi hj edge cp.2,supplied hi hj edge cq.2,
      supplied hi hj edge (reaches_self lab),supplied hi hj edge cu.2,
      supplied hi hj edge (reaches_self lbc),supplied hi hj edge (reaches_self lcb)⟩
  · intro i hi miss
    simp only [missA,Bool.or_eq_true,sp,sq,sr,or_assoc] at miss
    rcases miss with z | z | z
    · exact area_nosend_loose lab I i hi z
    · exact area_nosend_loose lab H i hi z
    · exact area_nosend_loose lab N i hi z
  · intro i hi miss
    simp only [missB,m,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,reaches_spec,su,sv,sr,sq] at miss
    rcases miss with (z | z) | ⟨nb,z | ⟨ff,z⟩⟩
    · exact area_nosend_loose lbc _ i hi z
    · exact area_nosend_loose lbc _ i hi z
    · exact e.late nb i hi (area_mono (fun _ h => h.1) z)
    · apply e.late nb i hi
      refine area_mono (I:=H) ?_ z
      intro p hp
      simp only [H,ite_eq_left ff] at hp
      exact hp.1
  · intro i hi miss
    simp only [missC,m,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,reaches_spec,sw,sv,sr,sq] at miss
    rcases miss with ((z | ⟨nc,z⟩) | ⟨nc,z⟩) | ⟨⟨nf,z⟩,other⟩
    · exact area_nosend_loose lcb _ i hi z
    · exact g.late nc i hi z
    · exact f.late nc i hi (area_mono (fun _ h => h.2) z)
    · have middle : Area es L a (fun j => (j,a) ∈ ab ∧ (j,a) ∉ ac) i := by
        refine area_mono (I:=H) ?_ z
        intro j hj
        simpa only [H,ite_eq_right nf] using hj
      by_cases nc : ¬path c a es
      · exact f.late nc i hi (area_mono (fun _ h => h.2) middle)
      obtain ⟨⟨late,nb⟩,ncb⟩ := other.resolve_left nc
      have cut : ¬List.IsPrefix ab ac := fun h => nf (decide_eq_true h)
      have miss := ((((ok.resolve_left nc).resolve_left nb).resolve_left ncb).resolve_left cut).resolve_left late
      exact miss i hi middle

theorem build_outside {R D : List Nat} (w : Setup es L R t) (p : (D++[a,b,c]).Perm R)
    (e : Link es L a b ab) (f : Link es L a c ac)
    (g : Link es L b c bc)
    (ok : ¬path c a es ∨ path b a es ∨ path c b es ∨ List.IsPrefix ab ac) :
    ∃ m S, Certificate es L a b c m S := by
  obtain ⟨lab,_,lbc,lcb⟩ := Tour.loose_triple w p
  obtain ⟨early,eb⟩ := toB lab lbc lcb e g
  apply build_control w p e f g early eb
  exact ok.imp_right (Or.imp_right (Or.imp_right Or.inl))

theorem build (w : Setup es L [a,b,c] t) (e : Link es L a b ab) (f : Link es L a c ac)
    (g : Link es L b c bc)
    (ok : ¬path c a es ∨ path b a es ∨ path c b es ∨ List.IsPrefix ab ac) :
    ∃ m S, Certificate es L a b c m S := by
  exact build_outside (D:=[]) w (List.Perm.refl _) e f g ok

end RA.Gate

