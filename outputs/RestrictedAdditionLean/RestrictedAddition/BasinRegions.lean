import RestrictedAddition.BasinFlags
import RestrictedAddition.ApexChain
import RestrictedAddition.InnerRegions

namespace RA.Basin
open Pair Grouped Gate

/-- A is the common sink and B → C is the fourth transfer. -/
structure Shape (es : History) (a b c d : Nat) : Prop where
  ba : (b,a) ∈ es
  ca : (c,a) ∈ es
  da : (d,a) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∉ es
  db : (d,b) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es

/-- Two cuts at u. The destination v has a possibly indirect cargo
condition F. The flag f is true when the sink cut is chosen first. -/
structure Trio (es : History) (L : List Nat) (u a v : Nat) (f : Bool)
    (F P Q R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es u i →
    (P i ∧ path i u es ∧ path i a es ∧ F i) ∨
    (Q i ∧ path i u es ∧ (if f then F i else path i a es)) ∨
    (R i ∧ path i u es)
  ep : ∀ i ∈ L, Ext L es P i → path i u es ∧ path i a es ∧ F i
  eq : ∀ i ∈ L, Ext L es Q i → path i u es ∧ (if f then F i else path i a es)
  er : ∀ i ∈ L, Ext L es R i → path i u es
  ma : NoSend L es u (fun i => P i ∨ Q i ∨ R i)
  mb : NoSend L es a (fun i => (f = true ∧ Q i) ∨ R i)
  mc : NoSend L es v (fun i => (f = false ∧ Q i) ∨ R i)

/-- The information from any of the three possible landing regions. -/
def Arrive (es : History) (u a : Nat) (f : Bool) (j : Target) (F P Q R : Pred) (i : Nat) :=
  match j with
  | .first => P i ∨ (path i u es ∧ path i a es ∧ F i)
  | .middle => Q i ∨ (path i u es ∧ (if f then F i else path i a es))
  | .last => R i ∨ path i u es

def ToB (es : History) (a b c : Nat) (f : Bool) (db : Target) (Q R U : Pred) :=
  Arrive es b a f db (Knows es c) Q R U

def ToD (es : History) (a b c d : Nat) (f h : Bool) (cd db : Target)
    (Q R U W X Y : Pred) :=
  Arrive es d a h cd (ToB es a b c f db Q R U) W X Y

end RA.Basin
