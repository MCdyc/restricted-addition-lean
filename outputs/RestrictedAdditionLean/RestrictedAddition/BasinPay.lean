import RestrictedAddition.BasinDefs

namespace RA.Basin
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
    {f g h : Bool} {cd db : Target} {S : Nat → Mask} (cert : Certificate es L a b c d f g h cd db S)
    (i : Nat) (hi : i ∈ L) :
    count (ban f g h cd db (S i)) + sends es [a,b,c,d] i ≤ 4 := by
  have ha := one_ban (cert.ma i hi)
  have hb := one_ban (cert.mb i hi)
  have hc := one_ban (cert.mc i hi)
  have hd := one_ban (cert.md i hi)
  simp only [count,sends_cons,show sends es [] i = 0 from rfl]
  omega

private theorem more_le (f g h : Bool) (cd db : Target) (s : Mask) (k : Out) : le s (more f g h cd db s k) := by
  simp [le,more]
  grind

private theorem point {es : History} {L : List Nat} {a b c d : Nat} {f g h : Bool} {cd db : Target}
    {S : Nat → Mask} (cert : Certificate es L a b c d f g h cd db S)
    (layer : Mask → Out) (mono : ∀ {s t : Mask}, le s t → sub (layer s) (layer t))
    (pt : ∀ s k, count (parents f g h cd db s k) + newCost (layer (more f g h cd db s k)) k ≤ count (layer s))
    (i : Nat) (hi : i ∈ L) :
    Tri.bit (Parents es a i) + Tri.bit (Parents es b i) + Tri.bit (Parents es c i) +
      Tri.bit (Parents es d i) ≤ Quad.value es L a (fun j => (layer (S j)).a) i +
      Quad.value es L b (fun j => (layer (S j)).b) i +
      Quad.value es L c (fun j => (layer (S j)).c) i +
      Quad.value es L d (fun j => (layer (S j)).d) i := by
  have inc := mono (more_le f g h cd db (S i) (known es a b c d i))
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
  have hp := pt (S i) (known es a b c d i)
  simp only [newCost,count,known] at hp ha hb hc hd xa xb xc xd
  omega

/-- Apply the four-layer bound in threshold order when D enters an early B region. -/
theorem Early.pay {es : History} {L : List Nat} {a b c d t : Nat}
    {f g h : Bool} {cd db : Target} {S : Nat → Mask}
    (w : Setup es L [a,b,c,d] t) (cert : Certificate es L a b c d f g h cd db S)
    (caps : sends es [a,b,c,d] a ≤ 3 ∧ sends es [a,b,c,d] b ≤ 0 ∧
      sends es [a,b,c,d] c ≤ 2 ∧ sends es [a,b,c,d] d ≤ 1)
    (layer : Mask → Out) (mono : ∀ {s t : Mask}, le s t → sub (layer s) (layer t))
    (cap : ∀ s, ((layer s).a → 1 ≤ count (ban f g h cd db s)) ∧
      ((layer s).b → 4 ≤ count (ban f g h cd db s)) ∧ ((layer s).c → 2 ≤ count (ban f g h cd db s)) ∧
      ((layer s).d → 3 ≤ count (ban f g h cd db s)))
    (pt : ∀ s k, count (parents f g h cd db s k) + newCost (layer (more f g h cd db s k)) k ≤ count (layer s)) :
    deg es a + deg es b + deg es c + deg es d ≤ (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have p : [b,d,c,a].Perm [a,b,c,d] :=
    (((List.Perm.swap c d [a]).cons b).trans (List.perm_middle (a:=a) (l₁:=[b,c,d]) (l₂:=[])))
  have wp := Gate.setup_perm w p
  have sent (i : Nat) : sends es [b,d,c,a] i = sends es [a,b,c,d] i := (p.filter _).length_eq
  have rooms : room es [b,d,c,a] t = room es [a,b,c,d] t := by
    funext i
    simp only [room,sent,List.length_cons,List.length_nil]
  have reord : sends es [b,d,c,a] b ≤ 0 ∧ sends es [b,d,c,a] d ≤ 1 ∧
      sends es [b,d,c,a] c ≤ 2 ∧ sends es [b,d,c,a] a ≤ 3 := by
    simp only [sent]
    exact ⟨caps.2.1,caps.2.2.2,caps.2.2.1,caps.1⟩
  have cnt := Quad.quad_count (X:=fun i => (layer (S i)).b) (Y:=fun i => (layer (S i)).d)
    (Z:=fun i => (layer (S i)).c) (W:=fun i => (layer (S i)).a)
    wp reord (by
      intro i hi
      have := point cert layer mono pt i hi
      omega)
  rw [show deg es a + deg es b + deg es c + deg es d =
    deg es b + deg es d + deg es c + deg es a by omega,← rooms]
  refine Nat.le_trans cnt (Nat.add_le_add_right (Quad.quad_charge wp ?_) 6)
  intro i hi
  obtain ⟨ha,hb,hc,hd⟩ := cap (S i)
  have bans := many_bans cert i hi
  rw [sent]
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have := hb e
    omega
  · have := hd e
    omega
  · have := hc e
    omega
  · have := ha e
    omega

/-- Apply the four-layer bound in threshold order when D enters a late B region. -/
theorem Late.pay {es : History} {L : List Nat} {a b c d t : Nat}
    {f g h : Bool} {cd db : Target} {S : Nat → Mask}
    (w : Setup es L [a,b,c,d] t) (cert : Certificate es L a b c d f g h cd db S)
    (caps : sends es [a,b,c,d] a ≤ 3 ∧ sends es [a,b,c,d] b ≤ 2 ∧
      sends es [a,b,c,d] c ≤ 1 ∧ sends es [a,b,c,d] d ≤ 0)
    (layer : Mask → Out) (mono : ∀ {s t : Mask}, le s t → sub (layer s) (layer t))
    (cap : ∀ s, ((layer s).a → 1 ≤ count (ban f g h cd db s)) ∧
      ((layer s).b → 2 ≤ count (ban f g h cd db s)) ∧ ((layer s).c → 3 ≤ count (ban f g h cd db s)) ∧
      ((layer s).d → 4 ≤ count (ban f g h cd db s)))
    (pt : ∀ s k, count (parents f g h cd db s k) + newCost (layer (more f g h cd db s k)) k ≤ count (layer s)) :
    deg es a + deg es b + deg es c + deg es d ≤ (L.map (room es [a,b,c,d] t)).sum + 6 := by
  have p : [d,c,b,a].Perm [a,b,c,d] := List.reverse_perm [a,b,c,d]
  have wp := Gate.setup_perm w p
  have sent (i : Nat) : sends es [d,c,b,a] i = sends es [a,b,c,d] i := (p.filter _).length_eq
  have rooms : room es [d,c,b,a] t = room es [a,b,c,d] t := by
    funext i
    simp only [room,sent,List.length_cons,List.length_nil]
  have reord : sends es [d,c,b,a] d ≤ 0 ∧ sends es [d,c,b,a] c ≤ 1 ∧
      sends es [d,c,b,a] b ≤ 2 ∧ sends es [d,c,b,a] a ≤ 3 := by
    simp only [sent]
    exact ⟨caps.2.2.2,caps.2.2.1,caps.2.1,caps.1⟩
  have cnt := Quad.quad_count (X:=fun i => (layer (S i)).d) (Y:=fun i => (layer (S i)).c)
    (Z:=fun i => (layer (S i)).b) (W:=fun i => (layer (S i)).a)
    wp reord (by
      intro i hi
      have := point cert layer mono pt i hi
      omega)
  rw [show deg es a + deg es b + deg es c + deg es d =
    deg es d + deg es c + deg es b + deg es a by omega,← rooms]
  refine Nat.le_trans cnt (Nat.add_le_add_right (Quad.quad_charge wp ?_) 6)
  intro i hi
  obtain ⟨ha,hb,hc,hd⟩ := cap (S i)
  have bans := many_bans cert i hi
  rw [sent]
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have := hd e
    omega
  · have := hc e
    omega
  · have := hb e
    omega
  · have := ha e
    omega

end RA.Basin
