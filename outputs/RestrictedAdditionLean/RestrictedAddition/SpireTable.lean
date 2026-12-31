import RestrictedAddition.SpireLayer

namespace RA.Spire.Packed

/-- Evaluate the region requirements on 65,536 rows in parallel.
The projection lemmas below connect these calculations to the ordinary
Boolean definitions used by a certificate. -/
def required (mode : Mode) (h : Bool) (m : Input Nat) (k : Bits Nat) : Input Nat :=
  let abc := k.a &&& k.b &&& k.c
  let bc := k.b &&& k.c
  let cd := k.c &&& k.d
  let a := if toQ mode then m.q ||| (k.a &&& k.c) else m.p ||| abc
  let b := if ab mode then m.u ||| bc else m.u ||| m.j ||| bc
  let p := if mode == .ac then abc &&& (m.t ||| cd) else abc
  let u := if ab mode then bc else bc &&& (m.t ||| (if mode == .ca then m.k else 0) ||| cd)
  let t := if ab mode then cd &&& (m.u ||| k.b)
    else if mode == .ca then cd &&& (m.p ||| abc) else cd
  ⟨p, k.a &&& (if first mode then k.c else k.b), k.a, u, k.b, t, k.c,
   k.d &&& a &&& b, k.d &&& (if h then b else a), k.d,
   if ab mode then cd else bc,
   if mode == .ac then abc else if mode == .ca then cd else 0⟩

def expanded (m n : Input Nat) : Input Nat :=
  ⟨m.p ||| n.p, m.q ||| n.q, m.r ||| n.r, m.u ||| n.u, m.s ||| n.s, m.t ||| n.t,
   m.v ||| n.v, m.w ||| n.w, m.x ||| n.x, m.y ||| n.y, m.j ||| n.j, m.k ||| n.k⟩

def pay (mode : Mode) (m n : Input Nat) : Bits Nat :=
  ⟨(m.p &&& n.p) ||| (m.q &&& n.q) ||| (m.r &&& n.r) ||| (if mode == .ac then m.k &&& n.k else 0),
   (m.u &&& n.u) ||| (m.s &&& n.s) ||| (if ab mode then 0 else m.j &&& n.j),
   (m.t &&& n.t) ||| (m.v &&& n.v) ||| (if ab mode then m.j &&& n.j else 0) |||
     (if mode == .ca then m.k &&& n.k else 0),
   (m.w &&& n.w) ||| (m.x &&& n.x) ||| (m.y &&& n.y)⟩

def violations (mode : Mode) (h : Bool) : Nat :=
  let n := required mode h masks labels
  errors (pay mode masks n) (formula mode h (expanded masks n)) labels (formula mode h masks)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem read_expanded (mode : Mode) (h : Bool) (m : Input Nat) (k : Bits Nat) (i : Nat) :
    readMask i (expanded m (required mode h m k)) = more mode h (readMask i m) (read i k) := by
  cases mode <;> cases h <;>
    simp [readMask,read,expanded,required,more,need,ab,toQ,first,Nat.testBit_or,Nat.testBit_and,
      show (Mode.ba0 == Mode.ca) = false from rfl, show (Mode.ba1 == Mode.ca) = false from rfl,
      show (Mode.ac == Mode.ca) = false from rfl]

theorem read_pay (mode : Mode) (h : Bool) (m : Input Nat) (k : Bits Nat) (i : Nat) :
    read i (pay mode m (required mode h m k)) = parents mode h (readMask i m) (read i k) := by
  cases mode <;> cases h <;>
    simp [readMask,read,pay,required,parents,need,ab,toQ,first,Nat.testBit_or,Nat.testBit_and,
      show (Mode.ba0 == Mode.ca) = false from rfl, show (Mode.ba1 == Mode.ca) = false from rfl,
      show (Mode.ac == Mode.ca) = false from rfl]

theorem all_good (mode : Mode) (h : Bool) : violations mode h = 0 := by
  cases mode <;> cases h <;> decide +kernel

def forbidden (mode : Mode) (h : Bool) (m : Input Nat) : Bits Nat :=
  let extra := if mode == .ac || mode == .ca then m.k else 0
  ⟨m.p ||| m.q ||| m.r ||| (if h then m.x else 0) ||| m.y ||| extra,
   (if first mode then m.q else 0) ||| m.r ||| m.u ||| m.s ||| (if h then 0 else m.x) ||| m.y ||| m.j,
   (if first mode then 0 else m.q) ||| m.r ||| m.s ||| m.t ||| m.v ||| m.j ||| extra,
   (if toQ mode then 0 else m.q) ||| m.r ||| m.s ||| m.v ||| m.w ||| m.x ||| m.y⟩

theorem read_ban (mode : Mode) (h : Bool) (m : Input Nat) (i : Nat) :
    read i (forbidden mode h m) = ban mode h (readMask i m) := by
  cases mode <;> cases h <;>
    simp [read,readMask,forbidden,ban,first,toQ,Nat.testBit_or] <;> rfl

private def atLeast (b : Bits Nat) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => (thresholds b).a
  | 2 => (thresholds b).b
  | 3 => (thresholds b).c
  | _ => (thresholds b).d

private theorem levels_ok (b : Bits Nat) (i : Nat) :
    ((thresholds b).a.testBit i → 1 ≤ count (read i b)) ∧
    ((thresholds b).b.testBit i → 2 ≤ count (read i b)) ∧
    ((thresholds b).c.testBit i → 3 ≤ count (read i b)) ∧
    ((thresholds b).d.testBit i → 4 ≤ count (read i b)) := by
  simp only [thresholds,read,count,Nat.testBit_and,Nat.testBit_or]
  generalize b.a.testBit i = a
  generalize b.b.testBit i = x
  generalize b.c.testBit i = c
  generalize b.d.testBit i = d
  revert a x c d
  decide +kernel

private theorem atLeast_ok (b : Bits Nat) (i k : Nat) (small : k ≤ 4)
    (h : (atLeast b k).testBit i) : k ≤ count (read i b) := by
  obtain ⟨a,x,c,d⟩ := levels_ok b i
  match k with
  | 0 => omega
  | 1 => exact a h
  | 2 => exact x h
  | 3 => exact c h
  | 4 => exact d h
  | _+5 => omega

private theorem below (x : Nat) (b : Bits Nat) (k : Nat) (small : k ≤ 4)
    (inc : (x &&& atLeast b k) = x) (i : Nat) (hx : x.testBit i) :
    k ≤ count (read i b) := by
  apply atLeast_ok b i k small
  have eq := congrArg (fun n : Nat => n.testBit i) inc
  simpa [Nat.testBit_and,hx] using eq

private theorem all_cap (mode : Mode) (h : Bool) :
    let x := formula mode h masks
    let b := forbidden mode h masks
    (x.a &&& atLeast b (4-(caps mode).a)) = x.a ∧
    (x.b &&& atLeast b (4-(caps mode).b)) = x.b ∧
    (x.c &&& atLeast b (4-(caps mode).c)) = x.c ∧
    (x.d &&& atLeast b (4-(caps mode).d)) = x.d := by
  cases mode <;> cases h <;> decide +kernel

theorem caps_at (mode : Mode) (h : Bool) (i : Nat) :
    let x := read i (formula mode h masks)
    let b := read i (forbidden mode h masks)
    (x.a → 4-(caps mode).a ≤ count b) ∧ (x.b → 4-(caps mode).b ≤ count b) ∧
    (x.c → 4-(caps mode).c ≤ count b) ∧ (x.d → 4-(caps mode).d ≤ count b) := by
  obtain ⟨a,b,c,d⟩ := all_cap mode h
  exact ⟨below _ _ _ (Nat.sub_le _ _) a i, below _ _ _ (Nat.sub_le _ _) b i,
    below _ _ _ (Nat.sub_le _ _) c i, below _ _ _ (Nat.sub_le _ _) d i⟩

end RA.Spire.Packed

namespace RA.Spire
open Packed

theorem layer_point (mode : Mode) (h : Bool) (s : Mask) (k : Out) :
    count (parents mode h s k) + newCost (layer mode h (more mode h s k)) k ≤
      count (layer mode h s) := by
  have ok := all_good mode h
  simp only [violations] at ok
  have result := good _ _ _ _ ok (idx s k)
  rw [read_pay,read_formula,read_formula,read_expanded,(rows s k).1,(rows s k).2] at result
  exact result

theorem layer_cap (mode : Mode) (h : Bool) (s : Mask) :
    ((layer mode h s).a → 4-(caps mode).a ≤ count (ban mode h s)) ∧
    ((layer mode h s).b → 4-(caps mode).b ≤ count (ban mode h s)) ∧
    ((layer mode h s).c → 4-(caps mode).c ≤ count (ban mode h s)) ∧
    ((layer mode h s).d → 4-(caps mode).d ≤ count (ban mode h s)) := by
  let k : Out := ⟨false,false,false,false⟩
  have e := caps_at mode h (idx s k)
  rw [read_formula,read_ban,(rows s k).1] at e
  exact e

end RA.Spire
