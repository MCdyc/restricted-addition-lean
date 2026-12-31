import RestrictedAddition.SpireShape

namespace RA.Spire
open Pair Grouped Gate Tail

abbrev Trio (es : History) (L : List Nat) (a b c : Nat) (f : Bool) :=
  Three es L a b c f (Knows es b) (Knows es c)

abbrev Duo (es : History) (L : List Nat) (a b : Nat) := Two es L a b (Knows es b)

/-- Split the first of two cones at an additional virtual contact. -/
structure Fork (es : History) (L : List Nat) (a b c : Nat)
    (F P J Q : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ F i) ∨
    (J i ∧ path i a es ∧ path i b es) ∨ (Q i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ F i
  ej : ∀ i ∈ L, Ext L es J i → path i a es ∧ path i b es
  eq : ∀ i ∈ L, Ext L es Q i → path i a es
  ma : NoSend L es a (fun i => P i ∨ J i ∨ Q i)
  mb : NoSend L es b Q
  mc : NoSend L es c J

/-- In the A→C case only, the first A cone is split once more. -/
structure Four (es : History) (L : List Nat) (a b c : Nat)
    (F P K Q R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ path i c es ∧ F i) ∨
    (K i ∧ path i a es ∧ path i b es ∧ path i c es) ∨
    (Q i ∧ path i a es ∧ path i c es) ∨ (R i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es ∧ F i
  ek : ∀ i ∈ L, Ext L es K i → path i a es ∧ path i b es ∧ path i c es
  eq : ∀ i ∈ L, Ext L es Q i → path i a es ∧ path i c es
  er : ∀ i ∈ L, Ext L es R i → path i a es
  ma : NoSend L es a (fun i => P i ∨ K i ∨ Q i ∨ R i)
  mb : NoSend L es b (fun i => Q i ∨ R i)
  mc : NoSend L es c (fun i => K i ∨ R i)

def ToA (es : History) (a b c : Nat) (z : Bool) (P Q : Pred) (i : Nat) :=
  if z then P i ∨ (path i a es ∧ path i b es ∧ path i c es)
  else Q i ∨ (path i a es ∧ path i c es)

def ToB (es : History) (b c : Nat) (U J : Pred) (i : Nat) :=
  U i ∨ J i ∨ (path i b es ∧ path i c es)

def ToC (es : History) (c d : Nat) (T K : Pred) (i : Nat) :=
  T i ∨ K i ∨ (path i c es ∧ path i d es)

structure AB (es : History) (L : List Nat) (a b c d : Nat) (f z h : Bool)
    (P Q R U S T V W X Y J : Pred) : Prop where
  aa : Trio es L a b c f P Q R
  bb : Duo es L b c U S
  cc : Fork es L c d b (fun i => U i ∨ path i b es) T J V
  dd : Three es L d a b h (ToA es a b c z P Q)
    (fun i => U i ∨ (path i b es ∧ path i c es)) W X Y
  dr : NoSend L es d (fun i => (z = true ∧ Q i) ∨ R i)
  ds : NoSend L es d S
  ok : z = true ∨ f = true

structure BA (es : History) (L : List Nat) (a b c d : Nat) (f h : Bool)
    (P Q R U S T V W X Y J : Pred) : Prop where
  aa : Trio es L a b c f P Q R
  bb : Fork es L b c c (fun i => T i ∨ (path i c es ∧ path i d es)) U J S
  cc : Duo es L c d T V
  dd : Three es L d a b h (ToA es a b c true P Q) (ToB es b c U J) W X Y
  dr : NoSend L es d (fun i => Q i ∨ R i)
  ds : NoSend L es d S

structure AC (es : History) (L : List Nat) (a b c d : Nat) (h : Bool)
    (P Q R U S T V W X Y J K : Pred) : Prop where
  aa : Four es L a b c (fun i => T i ∨ (path i c es ∧ path i d es)) P K Q R
  bb : Fork es L b c c (fun i => T i ∨ (path i c es ∧ path i d es)) U J S
  cc : Duo es L c d T V
  dd : Three es L d a b h (ToA es a b c false P Q) (ToB es b c U J) W X Y
  dr : NoSend L es d R
  ds : NoSend L es d S

structure CA (es : History) (L : List Nat) (a b c d : Nat) (h : Bool)
    (P Q R U S T V W X Y J K : Pred) : Prop where
  aa : Trio es L a b c true P Q R
  bb : Fork es L b c c (ToC es c d T K) U J S
  cc : Fork es L c d a (fun i => P i ∨ (path i a es ∧ path i b es ∧ path i c es)) T K V
  dd : Three es L d a b h (ToA es a b c false P Q) (ToB es b c U J) W X Y
  dr : NoSend L es d R
  ds : NoSend L es d S

end RA.Spire
