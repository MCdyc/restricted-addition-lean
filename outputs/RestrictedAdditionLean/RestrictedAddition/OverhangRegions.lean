import RestrictedAddition.SpireDuel

namespace RA.Overhang
open Pair Gate Grouped

def ToA (es : History) (a c : Nat) (Q : Pred) (i : Nat) :=
  Q i ∨ (path i a es ∧ path i c es)

def Forward (es : History) (c d : Nat) (e : Bool) (V X : Pred) (i : Nat) :=
  if e then V i ∨ (path i c es ∧ path i d es) else X i ∨ path i d es

structure Four (es : History) (L : List Nat) (a b c d : Nat) (e : Bool)
    (V X P J Q R : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es a i →
    (P i ∧ path i a es ∧ path i b es ∧ path i c es ∧ Forward es c d e V X i) ∨
    (J i ∧ path i a es ∧ path i b es ∧ path i c es) ∨
    (Q i ∧ path i a es ∧ path i c es) ∨ (R i ∧ path i a es)
  ep : ∀ i ∈ L, Ext L es P i → path i a es ∧ path i b es ∧ path i c es ∧ Forward es c d e V X i
  ej : ∀ i ∈ L, Ext L es J i → path i a es ∧ path i b es ∧ path i c es
  eq : ∀ i ∈ L, Ext L es Q i → path i a es ∧ path i c es
  er : ∀ i ∈ L, Ext L es R i → path i a es
  ma : NoSend L es a (fun i => P i ∨ J i ∨ Q i ∨ R i)
  mb : NoSend L es b (fun i => Q i ∨ R i)
  mc : NoSend L es c (fun i => (e = true ∧ J i) ∨ R i)
  md : e = false → NoSend L es d J

structure Fork (es : History) (L : List Nat) (d a : Nat) (F G X J Y : Pred) : Prop where
  pa : ∀ i ∈ L, Parents es d i →
    (X i ∧ path i d es ∧ F i ∧ G i) ∨
    (J i ∧ path i d es ∧ F i) ∨ (Y i ∧ path i d es)
  ep : ∀ i ∈ L, Ext L es X i → path i d es ∧ F i ∧ G i
  ej : ∀ i ∈ L, Ext L es J i → path i d es ∧ F i
  eq : ∀ i ∈ L, Ext L es Y i → path i d es
  ma : NoSend L es d (fun i => X i ∨ J i ∨ Y i)
  mb : NoSend L es a Y
  mc : NoSend L es a J

structure Front (es : History) (L : List Nat) (a b c d : Nat) (e g : Bool)
    (P Q R U S T V W X Y J : Pred) : Prop where
  aa : Four es L a b c d e V X P J Q R
  bb : Tail.Three es L b c d g (Knows es c)
    (fun i => X i ∨ (path i d es ∧ ToA es a c Q i)) U S T
  cc : Spire.Duo es L c d V W
  dd : Tail.Two es L d a (ToA es a c Q) X Y
  dr : NoSend L es d R
  by' : NoSend L es b Y

structure Back (es : History) (L : List Nat) (a b c d : Nat) (g : Bool)
    (P Q R U S T V W X Y J K : Pred) : Prop where
  aa : Spire.Trio es L a b c true P Q R
  bb : Tail.Three es L b c d g (Knows es c)
    (fun i => X i ∨ J i ∨ (path i d es ∧ ToA es a c Q i)) U S T
  cc : Spire.Fork es L c d a (Outer.Arrive es a b c P) V K W
  dd : Fork es L d a (ToA es a c Q) (Outer.Arrive es a b c P) X J Y
  dr : NoSend L es d R
  by' : NoSend L es b Y

end RA.Overhang
