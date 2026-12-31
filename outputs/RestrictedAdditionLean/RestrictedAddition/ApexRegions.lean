import RestrictedAddition.SideRegions

namespace RA.Apex
open Pair Grouped Gate

structure Shape (es : History) (a b c d : Nat) : Prop where
  ab : (a,b) ∈ es
  ac : (a,c) ∈ es
  ad : (a,d) ∈ es
  bc : (b,c) ∈ es
  bd : (b,d) ∉ es
  db : (d,b) ∉ es
  cd : (c,d) ∉ es
  dc : (d,c) ∉ es

def ToB (es : History) (b c : Nat) (db : Bool) (S T : Pred) (i : Nat) :=
  if db then T i ∨ path i b es else S i ∨ (path i b es ∧ path i c es)

def ToD (es : History) (b c d : Nat) (cd db : Bool) (S T X Y : Pred) (i : Nat) :=
  if cd then Y i ∨ path i d es else X i ∨ (path i d es ∧ ToB es b c db S T i)

structure Third (es : History) (L : List Nat) (b c d : Nat) (cd db : Bool)
    (S T V W X Y : Pred) : Prop where
  pc : ∀ i ∈ L, Parents es c i → (V i ∧ path i c es ∧ ToD es b c d cd db S T X Y i) ∨
    (W i ∧ path i c es)
  ev : ∀ i ∈ L, Ext L es V i → path i c es ∧ ToD es b c d cd db S T X Y i
  ew : ∀ i ∈ L, Ext L es W i → path i c es
  mc : NoSend L es c (fun i => V i ∨ W i)
  md : NoSend L es d W

structure Last (es : History) (L : List Nat) (b c d : Nat) (db : Bool)
    (S T X Y : Pred) : Prop where
  pd : ∀ i ∈ L, Parents es d i → (X i ∧ path i d es ∧ ToB es b c db S T i) ∨
    (Y i ∧ path i d es)
  ex : ∀ i ∈ L, Ext L es X i → path i d es ∧ ToB es b c db S T i
  ey : ∀ i ∈ L, Ext L es Y i → path i d es
  md : NoSend L es d (fun i => X i ∨ Y i)
  mb : NoSend L es b Y

end RA.Apex
