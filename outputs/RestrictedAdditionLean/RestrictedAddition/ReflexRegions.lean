import RestrictedAddition.DiagonalBuild
import RestrictedAddition.ReflexDefs

namespace RA.Reflex
open Pair Gate Grouped

structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  bc : (b,c) ∈ es
  db : (d,b) ∈ es
  ad : (a,d) ∉ es
  da : (d,a) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es

def Arrive (es : History) (a b c : Nat) (f : Bool) (j : Target)
    (P Q R : Pred) (i : Nat) :=
  match j with
  | .p => P i ∨ (path i a es ∧ path i b es ∧ path i c es)
  | .q => Q i ∨ (path i a es ∧ path i (if f then c else b) es)
  | .r => R i ∨ path i a es

structure ToA (es : History) (L : List Nat) (a b c d : Nat) (f : Bool) (j : Target)
    (P Q R : Pred) (l : History) : Prop where
  pre : List.IsPrefix l es
  late : NoSend L es a (Gate.Late es L d l)
  pass : Cargo es L d (Parents l d) (Arrive es a b c f j P Q R)
  lateC : (j = .r ∨ (j = .q ∧ f = false)) → NoSend L es c (Gate.Late es L d l)

structure Fourth (es : History) (L : List Nat) (a b c d : Nat) (f h : Bool) (j : Target)
    (P Q R W X Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i →
    (W i ∧ path i d es ∧ path i b es ∧ Arrive es a b c f j P Q R i) ∨
    (X i ∧ path i d es ∧ (if h then path i b es else Arrive es a b c f j P Q R i)) ∨
    (Y i ∧ path i d es)
  ew : ∀ i ∈ L, Ext L es W i → path i d es ∧ path i b es ∧ Arrive es a b c f j P Q R i
  ex : ∀ i ∈ L, Ext L es X i → path i d es ∧ (if h then path i b es else Arrive es a b c f j P Q R i)
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d (fun i => W i ∨ X i ∨ Y i)
  ma : NoSend L es a (fun i => (h = true ∧ X i) ∨ Y i)
  mb : NoSend L es b (fun i => (h = false ∧ X i) ∨ Y i)
  mc : NoSend L es c (fun i => (mid f h j = false ∧ X i) ∨ Y i)

def Carry (es : History) (a b c d : Nat) (f h : Bool) (j : Target)
    (P Q R W X : Pred) (i : Nat) :=
  if mid f h j then W i ∨ X i ∨ (path i d es ∧ path i b es)
  else W i ∨ (path i d es ∧ path i b es ∧ Arrive es a b c f j P Q R i)

structure Third (es : History) (L : List Nat) (a b c d : Nat) (f h : Bool) (j : Target)
    (P Q R T V W X : Pred) : Prop where
  pc : ∀ i ∈ L, Parents es c i →
    (T i ∧ path i c es ∧ Carry es a b c d f h j P Q R W X i) ∨ (V i ∧ path i c es)
  et : ∀ i ∈ L, Ext L es T i → path i c es ∧ Carry es a b c d f h j P Q R W X i
  ev : ∀ i ∈ L, Ext L es V i → path i c es
  mc : NoSend L es c (fun i => T i ∨ V i)
  md : NoSend L es d V

end RA.Reflex
