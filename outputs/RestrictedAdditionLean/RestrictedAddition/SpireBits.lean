import RestrictedAddition.SpireDefs

namespace RA.Spire.Packed

/-- A natural number stores a column of a truth table. Its bit at
`row bs` is the answer on the Boolean input bs. -/
def row : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0) + row bs

theorem row_lt (bs : List Bool) : row bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [row,List.length_cons,Nat.pow_succ]
    split <;> omega

def col : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, 0 => (2^(2^n) - 1) <<< (2^n)
  | n+1, j+1 =>
    let a := col n j
    a % (2^(2^n)) ||| (a <<< (2^n))

theorem head (b : Bool) (bs : List Bool) :
    (col (bs.length+1) 0).testBit (row (b::bs)) = b := by
  have := row_lt bs
  rw [col,row,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  cases b <;> simp <;> omega

theorem tail (b : Bool) (bs : List Bool) (j : Nat) :
    (col (bs.length+1) (j+1)).testBit (row (b::bs)) =
      (col bs.length j).testBit (row bs) := by
  have lt := row_lt bs
  simp only [col,row,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  cases b
  · simp [lt,Nat.not_le.mpr lt]
  · simp
    omega

structure Input (α : Type) where
  p : α
  q : α
  r : α
  u : α
  s : α
  t : α
  v : α
  w : α
  x : α
  y : α
  j : α
  k : α

structure Bits (α : Type) where
  a : α
  b : α
  c : α
  d : α

def readMask (i : Nat) (m : Input Nat) : Mask :=
  ⟨m.p.testBit i,m.q.testBit i,m.r.testBit i,m.u.testBit i,m.s.testBit i,m.t.testBit i,m.v.testBit i,m.w.testBit i,m.x.testBit i,m.y.testBit i,m.j.testBit i,m.k.testBit i⟩

def read (i : Nat) (m : Bits Nat) : Out :=
  ⟨m.a.testBit i,m.b.testBit i,m.c.testBit i,m.d.testBit i⟩

def idx (s : Mask) (k : Out) :=
  row [s.p,s.q,s.r,s.u,s.s,s.t,s.v,s.w,s.x,s.y,s.j,s.k,k.a,k.b,k.c,k.d]

def masks : Input Nat :=
  ⟨col 16 0,col 16 1,col 16 2,col 16 3,col 16 4,col 16 5,col 16 6,col 16 7,col 16 8,col 16 9,col 16 10,col 16 11⟩

def labels : Bits Nat := ⟨col 16 12,col 16 13,col 16 14,col 16 15⟩

private def atRow (bs : List Bool) (j : Nat) := (col bs.length j).testBit (row bs)
private theorem here (b : Bool) (bs : List Bool) : atRow (b::bs) 0 = b := head b bs
private theorem skip (b : Bool) (bs : List Bool) (j : Nat) :
    atRow (b::bs) (j+1) = atRow bs j := tail b bs j

theorem rows (s : Mask) (k : Out) : readMask (idx s k) masks = s ∧ read (idx s k) labels = k := by
  simp only [readMask,read,masks,labels,idx]
  let bs := [s.p,s.q,s.r,s.u,s.s,s.t,s.v,s.w,s.x,s.y,s.j,s.k,k.a,k.b,k.c,k.d]
  change (⟨atRow bs 0,atRow bs 1,atRow bs 2,atRow bs 3,atRow bs 4,atRow bs 5,atRow bs 6,atRow bs 7,atRow bs 8,atRow bs 9,atRow bs 10,atRow bs 11⟩ : Mask) = s ∧
    (⟨atRow bs 12,atRow bs 13,atRow bs 14,atRow bs 15⟩ : Out) = k
  simp [bs,here,skip]

/-- Count the number of true bits by four threshold tests. -/
def thresholds (m : Bits Nat) : Bits Nat :=
  let x := m.a ||| m.b
  let y := m.a &&& m.b
  let z := m.c ||| m.d
  let w := m.c &&& m.d
  ⟨x ||| z, y ||| w ||| (x &&& z), (y &&& z) ||| (x &&& w), y &&& w⟩

private def levels (m : Out) : Out :=
  let x := m.a || m.b
  let y := m.a && m.b
  let z := m.c || m.d
  let w := m.c && m.d
  ⟨x || z, y || w || (x && z), (y && z) || (x && w), y && w⟩

theorem read_levels (i : Nat) (m : Bits Nat) :
    read i (thresholds m) = levels (read i m) := by
  simp only [read,thresholds,levels,Nat.testBit_or,Nat.testBit_and]

def overlap (m n : Bits Nat) : Nat :=
  (m.a &&& n.a) ||| (m.b &&& n.b) ||| (m.c &&& n.c) ||| (m.d &&& n.d)

def merge (m n : Bits Nat) : Bits Nat :=
  ⟨m.a ||| n.a,m.b ||| n.b,m.c ||| n.c,m.d ||| n.d⟩

def diff (x y : Bits Nat) : Bits Nat :=
  ⟨x.a ^^^ (x.a &&& y.a), x.b ^^^ (x.b &&& y.b),
   x.c ^^^ (x.c &&& y.c), x.d ^^^ (x.d &&& y.d)⟩

private def minus (x y : Out) : Out :=
  ⟨x.a && !y.a,x.b && !y.b,x.c && !y.c,x.d && !y.d⟩

private def joined (x y : Out) : Out :=
  ⟨x.a || y.a,x.b || y.b,x.c || y.c,x.d || y.d⟩

private def hit (m n : Out) : Bool :=
  (m.a && n.a) || (m.b && n.b) || (m.c && n.c) || (m.d && n.d)

private theorem diff_read (i : Nat) (x y : Bits Nat) :
    read i (diff x y) = minus (read i x) (read i y) := by
  have b : ∀ p q : Bool, (p ^^ (p && q)) = (p && !q) := by decide
  simp only [read,minus,diff,Nat.testBit_xor,Nat.testBit_and,b]

private theorem merge_read (i : Nat) (x y : Bits Nat) :
    read i (merge x y) = joined (read i x) (read i y) := by
  simp only [read,merge,joined,Nat.testBit_or]

private theorem hit_read (i : Nat) (x y : Bits Nat) :
    (overlap x y).testBit i = hit (read i x) (read i y) := by
  simp only [read,overlap,hit,Nat.testBit_and,Nat.testBit_or]

private theorem disjoint_count (m n : Out) :
    hit m n = false → count m + count n = count (joined m n) := by
  suffices ∀ a b c d w x y z : Bool, hit ⟨a,b,c,d⟩ ⟨w,x,y,z⟩ = false →
      count ⟨a,b,c,d⟩ + count ⟨w,x,y,z⟩ = count (joined ⟨a,b,c,d⟩ ⟨w,x,y,z⟩) from
    this m.a m.b m.c m.d n.a n.b n.c n.d
  decide +kernel

private theorem compare_count (m n : Out) :
    hit (levels m) (minus (levels m) (levels n)) = false → count m ≤ count n := by
  suffices ∀ a b c d w x y z : Bool,
      hit (levels ⟨a,b,c,d⟩) (minus (levels ⟨a,b,c,d⟩) (levels ⟨w,x,y,z⟩)) = false →
      count ⟨a,b,c,d⟩ ≤ count ⟨w,x,y,z⟩ from this m.a m.b m.c m.d n.a n.b n.c n.d
  decide +kernel

def errors (p m k x : Bits Nat) : Nat :=
  let diffSet := diff m k
  let lhs := thresholds (merge p diffSet)
  overlap p diffSet ||| overlap lhs (diff lhs (thresholds x))

theorem good (p m k x : Bits Nat) (h : errors p m k x = 0) (i : Nat) :
    count (read i p) + newCost (read i m) (read i k) ≤ count (read i x) := by
  have e := congrArg (fun t : Nat => t.testBit i) h
  simp only [errors,Nat.testBit_or,hit_read,diff_read,read_levels,merge_read,
    Nat.zero_testBit,Bool.or_eq_false_iff] at e
  exact Nat.le_trans (Nat.le_of_eq (disjoint_count _ _ e.1)) (compare_count _ _ e.2)

end RA.Spire.Packed
