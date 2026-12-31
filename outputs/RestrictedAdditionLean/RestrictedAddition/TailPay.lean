import RestrictedAddition.TailDefs

namespace RA.Tail
open Pair Grouped

private theorem nat_bit (x : Bool) : (x.toNat : Int) = Tri.bit x := by
  cases x <;> simp [Tri.bit]

private theorem below {P : Prop} {x : Bool} (h : P → x) : Tri.bit P ≤ (x.toNat : Int) := by
  rw [nat_bit]
  unfold Tri.bit
  split <;> split <;> grind

private theorem slot_num {x y k : Bool} {z : Int} (inc : x → y)
    (bd : z ≤ ((y && !x).toNat : Int)) :
    (x.toNat : Int) ≤ min (x.toNat : Int) ((k.toNat : Int) - z) + (y && !k).toNat := by
  cases x <;> cases y <;> cases k <;> simp at inc bd ⊢ <;> omega

private theorem pay_slot {es : History} {L : List Nat} {i a : Nat}
    (X : Nat → Bool) {y : Bool} (inc : X i → y)
    (cross : ∀ j ∈ L, (i,j) ∈ es → X j → y) :
    ((X i).toNat : Int) ≤ Quad.value es L a (fun j => X j) i +
      (y && !(reaches i a es)).toNat := by
  have bd : Tri.bit (Ext L es (fun j => X j) i) ≤ ((y && !(X i)).toNat : Int) := by
    apply below
    rintro ⟨hn,j,hj,hx,e⟩
    exact (Bool.and_eq_true _ _).mpr ⟨cross j hj e hx,by simpa using hn⟩
  have eq : ((reaches i a es).toNat : Int) = Tri.bit (Knows es a i) := by
    rw [nat_bit,propext (reaches_spec i a es)]
    rfl
  unfold Quad.value
  rw [← eq,← nat_bit]
  exact slot_num inc bd

private theorem sends_cons (es : History) (L : List Nat) (a i : Nat) :
    sends es (a::L) i = (decide ((a,i) ∈ es)).toNat + sends es L i := by
  by_cases h : (a,i) ∈ es <;> simp [sends,h,Nat.add_comm]

private theorem one_ban {z : Bool} {P : Prop} [Decidable P] (h : z → ¬ P) :
    z.toNat + (decide P).toNat ≤ 1 := by
  cases z <;> by_cases e : P <;> simp_all

private theorem many_bans {es : History} {L : List Nat} {a b c d : Nat}
    {mode : Mode} {f : Bool} {S : Nat → Mask} (cert : Certificate es L a b c d mode f S)
    (i : Nat) (hi : i ∈ L) :
    count (ban mode f (S i)) + sends es [a,b,c,d] i ≤ 4 := by
  have ha := one_ban (cert.ma i hi)
  have hb := one_ban (cert.mb i hi)
  have hc := one_ban (cert.mc i hi)
  have hd := one_ban (cert.md i hi)
  simp only [count,sends_cons,show sends es [] i = 0 from rfl]
  omega

private theorem more_le (mode : Mode) (f : Bool) (s : Mask) (k : Out) : le s (more mode f s k) := by
  simp [le,more]
  grind

private theorem point {es : History} {L : List Nat} {a b c d : Nat} {mode : Mode} {f : Bool}
    {S : Nat → Mask} (cert : Certificate es L a b c d mode f S)
    (layer : Mask → Out) (mono : ∀ {s t : Mask}, le s t → sub (layer s) (layer t))
    (pt : ∀ s k, count (parents mode f s k) + newCost (layer (more mode f s k)) k ≤ count (layer s))
    (i : Nat) (hi : i ∈ L) :
    Tri.bit (Parents es a i) + Tri.bit (Parents es b i) + Tri.bit (Parents es d i) +
      Tri.bit (Parents es c i) ≤ Quad.value es L a (fun j => (layer (S j)).a) i +
      Quad.value es L b (fun j => (layer (S j)).b) i +
      Quad.value es L d (fun j => (layer (S j)).d) i +
      Quad.value es L c (fun j => (layer (S j)).c) i := by
  have inc := mono (more_le mode f (S i) (known es a b c d i))
  have step (j : Nat) (hj : j ∈ L) (e : (i,j) ∈ es) := mono (cert.edge i hi j hj e)
  have xa := pay_slot (a:=a) (es:=es) (L:=L) (i:=i) (fun j => (layer (S j)).a)
    inc.1 (fun j hj e => (step j hj e).1)
  have xb := pay_slot (a:=b) (es:=es) (L:=L) (i:=i) (fun j => (layer (S j)).b)
    inc.2.1 (fun j hj e => (step j hj e).2.1)
  have xc := pay_slot (a:=c) (es:=es) (L:=L) (i:=i) (fun j => (layer (S j)).c)
    inc.2.2.1 (fun j hj e => (step j hj e).2.2.1)
  have xd := pay_slot (a:=d) (es:=es) (L:=L) (i:=i) (fun j => (layer (S j)).d)
    inc.2.2.2 (fun j hj e => (step j hj e).2.2.2)
  have ha := below (cert.pa i hi)
  have hb := below (cert.pb i hi)
  have hc := below (cert.pc i hi)
  have hd := below (cert.pd i hi)
  have h := pt (S i) (known es a b c d i)
  simp only [newCost,count,known] at h ha hb hc hd xa xb xc xd
  omega

private theorem ordered {es : History} {L R : List Nat} {a b c d t : Nat}
    (w : Setup es L R t) (p : [a,b,c,d].Perm R)
    (X Y Z W : Pred)
    (limits : sends es R a ≤ 0 ∧ sends es R b ≤ 1 ∧
      sends es R c ≤ 2 ∧ sends es R d ≤ 3)
    (ok : ∀ i ∈ L, (X i → sends es R i ≤ 0) ∧ (Y i → sends es R i ≤ 1) ∧
      (Z i → sends es R i ≤ 2) ∧ (W i → sends es R i ≤ 3))
    (pt : ∀ i ∈ L, Tri.bit (Parents es a i) + Tri.bit (Parents es b i) +
      Tri.bit (Parents es c i) + Tri.bit (Parents es d i) ≤
      Quad.value es L a X i + Quad.value es L b Y i +
      Quad.value es L c Z i + Quad.value es L d W i) :
    deg es a + deg es b + deg es c + deg es d ≤ (L.map (room es R t)).sum + 6 := by
  have wp := Gate.setup_perm w p
  have sent (i : Nat) : sends es [a,b,c,d] i = sends es R i := (p.filter _).length_eq
  have rooms : room es [a,b,c,d] t = room es R t := by
    funext i
    simp only [room,sent,p.length_eq]
  rw [← rooms]
  refine Nat.le_trans (Quad.quad_count wp ?_ pt)
    (Nat.add_le_add_right (Quad.quad_charge wp ?_) 6)
  · simpa only [sent] using limits
  · simpa only [sent] using ok

/-- Each mode gives a permutation of the four available thresholds. -/
theorem pay {es : History} {L : List Nat} {a b c d t : Nat} {mode : Mode} {f : Bool}
    {S : Nat → Mask}
    (w : Setup es L [a,b,c,d] t) (cert : Certificate es L a b c d mode f S)
    (limits : sends es [a,b,c,d] a ≤ (caps mode).a ∧
      sends es [a,b,c,d] b ≤ (caps mode).b ∧ sends es [a,b,c,d] c ≤ (caps mode).c ∧
      sends es [a,b,c,d] d ≤ (caps mode).d)
    (layer : Mask → Out) (mono : ∀ {s t : Mask}, le s t → sub (layer s) (layer t))
    (cap : ∀ s, ((layer s).a → 4 - (caps mode).a ≤ count (ban mode f s)) ∧
      ((layer s).b → 4 - (caps mode).b ≤ count (ban mode f s)) ∧
      ((layer s).c → 4 - (caps mode).c ≤ count (ban mode f s)) ∧
      ((layer s).d → 4 - (caps mode).d ≤ count (ban mode f s)))
    (pt : ∀ s k, count (parents mode f s k) +
      newCost (layer (more mode f s k)) k ≤ count (layer s)) :
    deg es a + deg es b + deg es c + deg es d ≤ (L.map (room es [a,b,c,d] t)).sum + 6 := by
  let A : Pred := fun i => (layer (S i)).a
  let B : Pred := fun i => (layer (S i)).b
  let C : Pred := fun i => (layer (S i)).c
  let D : Pred := fun i => (layer (S i)).d
  have ok (i : Nat) (hi : i ∈ L) :
      (A i → sends es [a,b,c,d] i ≤ (caps mode).a) ∧
      (B i → sends es [a,b,c,d] i ≤ (caps mode).b) ∧
      (C i → sends es [a,b,c,d] i ≤ (caps mode).c) ∧
      (D i → sends es [a,b,c,d] i ≤ (caps mode).d) := by
    obtain ⟨ha,hb,hc,hd⟩ := cap (S i)
    have h := many_bans cert i hi
    refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
    · have := ha e
      omega
    · have := hb e
      omega
    · have := hc e
      omega
    · have := hd e
      omega
  have pd : [d,a,b,c].Perm [a,b,c,d] :=
    (List.perm_middle (a:=d) (l₁:=[a,b,c]) (l₂:=[])).symm
  have hp := point cert layer mono pt
  obtain ⟨ha,hb,hc,hd⟩ := limits
  have opts : caps mode = ⟨3,1,2,0⟩ ∨ caps mode = ⟨2,1,3,0⟩ ∨ caps mode = ⟨1,3,2,0⟩ := by
    cases mode <;> simp [caps]
  rcases opts with e | e | e <;> rw [e] at ha hb hc hd ok
  · have p : [d,b,c,a].Perm [a,b,c,d] :=
      ((List.perm_middle (a:=a) (l₁:=[b,c]) (l₂:=[])).cons d).trans pd
    have res := ordered w p D B C A ⟨hd,hb,hc,ha⟩ (by
      intro i hi
      obtain ⟨u,v,x,y⟩ := ok i hi
      exact ⟨y,v,x,u⟩) (by
        intro i hi
        have := hp i hi
        unfold A B C D
        omega)
    omega
  · have p : [d,b,a,c].Perm [a,b,c,d] := ((List.Perm.swap a b [c]).cons d).trans pd
    have res := ordered w p D B A C ⟨hd,hb,ha,hc⟩ (by
      intro i hi
      obtain ⟨u,v,x,y⟩ := ok i hi
      exact ⟨y,v,u,x⟩) (by
        intro i hi
        have := hp i hi
        unfold A B C D
        omega)
    omega
  · have p : [d,a,c,b].Perm [a,b,c,d] := (((List.Perm.swap b c []).cons a).cons d).trans pd
    have res := ordered w p D A C B ⟨hd,ha,hc,hb⟩ (by
      intro i hi
      obtain ⟨u,v,x,y⟩ := ok i hi
      exact ⟨y,u,x,v⟩) (by
        intro i hi
        have := hp i hi
        unfold A B C D
        omega)
    omega

end RA.Tail
