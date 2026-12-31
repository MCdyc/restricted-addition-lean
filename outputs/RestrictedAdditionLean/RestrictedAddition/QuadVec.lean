import RestrictedAddition.CutExamples

namespace RA.Quad
open Tri

@[ext] structure Vec where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

instance : Zero Vec := ⟨⟨0,0,0,0⟩⟩
instance : Add Vec := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩

def sm (q : Rat) (x : Vec) : Vec := ⟨q*x.a,q*x.b,q*x.c,q*x.d⟩

@[simp] theorem add_a (x y : Vec) : (x+y).a=x.a+y.a := rfl
@[simp] theorem add_b (x y : Vec) : (x+y).b=x.b+y.b := rfl
@[simp] theorem add_c (x y : Vec) : (x+y).c=x.c+y.c := rfl
@[simp] theorem add_d (x y : Vec) : (x+y).d=x.d+y.d := rfl
@[simp] theorem zero_a : (0:Vec).a=0 := rfl
@[simp] theorem zero_b : (0:Vec).b=0 := rfl
@[simp] theorem zero_c : (0:Vec).c=0 := rfl
@[simp] theorem zero_d : (0:Vec).d=0 := rfl

def ea : Vec := ⟨1,0,0,0⟩
def eb : Vec := ⟨0,1,0,0⟩
def ec : Vec := ⟨0,0,1,0⟩
def ed : Vec := ⟨0,0,0,1⟩
def va : Vec := ⟨1,3,3,1⟩
def vb : Vec := ⟨0,1,2,1⟩
def vc : Vec := ⟨0,0,1,1⟩
def vd : Vec := ⟨0,0,0,1⟩

abbrev Space := Vec → Prop
structure Closed (S : Space) : Prop where
  zero : S 0
  add : ∀ {x y}, S x → S y → S (x+y)
  scale : ∀ (q : Rat) {x}, S x → S (sm q x)

def grow (S : Space) (v : Vec) : Space :=
  fun y => ∃ x, S x ∧ ∃ q, y = x + sm q v

def pa (S : Space) := ∃ x, S x ∧ x.a ≠ 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0
def pb (S : Space) := ∃ x, S x ∧ x.b ≠ 0 ∧ x.c = 0 ∧ x.d = 0
def pc (S : Space) := ∃ x, S x ∧ x.c ≠ 0 ∧ x.d = 0
def pd (S : Space) := ∃ x, S x ∧ x.d ≠ 0

noncomputable def rank (S : Space) : Int := bit (pa S) + bit (pb S) + bit (pc S) + bit (pd S)

def hull (s : Space) : Space :=
  fun x => ∀ T : Space, Closed T → (∀ y, s y → T y) → T x

theorem hull_closed (s : Space) : Closed (hull s) :=
  ⟨fun _ h _ => h.zero,fun a b _ h f => h.add (a _ h f) (b _ h f),
    fun q {_} a _ h f => h.scale q (a _ h f)⟩
theorem hull_mem {s : Space} {x} (h : s x) : hull s x := fun _ _ sub => sub x h

def flag (A B C D : Prop) : Space :=
  hull (fun v => (A ∧ v = va) ∨ (B ∧ v = vb) ∨ (C ∧ v = vc) ∨ (D ∧ v = vd))

end RA.Quad
