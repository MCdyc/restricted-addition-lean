import RestrictedAddition.DropFirst
import RestrictedAddition.SpireDuel
import RestrictedAddition.ApexLate

namespace RA.Overhang
open Pair Gate Grouped

/-- A contact with the middle region at A forces a D cut excluding
both A and B from its late inputs. The contact cannot land after A → C,
since a hit there would also carry C. -/
theorem cut {es l k s r : History} {L : List Nat} {a b c d t : Nat}
    (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d]) (ch : Spire.Shape es a b c d)
    (ad : ¬Points es L a d) (ab : es = l ++ (a,b)::s) (ac : es = k ++ (a,c)::r)
    (lk : l ⊆ k) (hit : ¬NoSend L es d (Tail.Between es L a l k)) :
    ∃ v, Tail.Slice es L d a v (fun i =>
      Tail.Between es L a l k i ∨ (path i a es ∧ path i c es)) ∧ Miss es L d b v := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have lab := Outer.loose w ha hb nd.1.1
  have lac := Outer.loose w ha hc nd.1.2.1
  have lad := Outer.loose w ha hd nd.1.2.2
  have lda := Outer.loose w hd ha (Ne.symm nd.1.2.2)
  have ldb := Outer.loose w hd hb (Ne.symm nd.2.1.2)
  have ba := Outer.no_back w cl ha hb ch.ab
  have ca := Outer.no_back w cl ha hc ch.ac
  have an : ¬path a d es := fun p => ch.ad (cl a ha d hd nd.1.2.2 p)
  have bn : ¬path b d es := fun p => ch.bd (cl b hb d hd nd.2.1.2 p)
  have da : ¬path d a es := fun p => ch.da (cl d hd a ha (Ne.symm nd.1.2.2) p)
  have forbid := Drop.after_ac lac lad ac ch.cd ca da an
  have bb := Tail.actual_cut lab ab ba
  have cc := Tail.actual_cut lac ac ca
  have mb : Miss es L a b k := fun i hi area =>
    bb.ban i hi (area_mono (I:=fun p => (p,a) ∉ k) (fun _ h m => h (lk m)) area)
  have q := Tail.truncate lab bb cc mb
  rcases Apex.reverse_cut lad ldb ab ch.da an bn da ad with no|⟨v,u,x,eq,hx,tx,ma,md⟩
  · exact (hit (fun i hi area => no i hi
      (area_mono (I:=fun p => (p,a) ∉ l ∧ (p,a) ∈ k) (fun _ h => h.1) area))).elim
  have dx : (d,x) ∈ es := by rw [eq]; simp
  have qx : Tail.Between es L a l k x := by
    obtain ⟨j,z,p,e,hp,late,walk⟩ := tx
    have early : (p,a) ∈ k := Classical.byContradiction
      (fun np => forbid x hx ⟨j,z,p,e,hp,np,walk⟩ dx)
    exact ⟨j,z,p,e,hp,⟨late,early⟩,walk⟩
  exact ⟨v,⟨⟨_,eq.symm⟩,ma,Tail.aim lda hx qx q.eq (cut_cargo w.hf eq)⟩,md⟩

end RA.Overhang
