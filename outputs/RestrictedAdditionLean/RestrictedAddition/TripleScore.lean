import RestrictedAddition.RemainingFour

namespace RA.Grouped
open Gate Pair

variable {es ab bc ca : History} {L R S : List Nat} {a b c t : Nat}

/-- Local degree estimate before including the ordinary rows' degrees. -/
private def Paid (es : History) (L R : List Nat) (t : Nat) : Prop :=
  (R.map (deg es)).sum ≤ (L.map (room es R t)).sum + 3

private theorem paid_perm (p : S.Perm R) (k : Paid es L S t) : Paid es L R t := by
  have e : room es R t = room es S t := by
    funext i
    unfold room sends
    rw [p.length_eq, (p.filter (fun j => decide ((j,i) ∈ es))).length_eq]
  unfold Paid at *
  rw [← (p.map (deg es)).sum_nat, e]
  exact k

private theorem paid_three (k : deg es a + deg es b + deg es c ≤
    (L.map (room es [a,b,c] t)).sum + 3) : Paid es L [a,b,c] t := by
  simpa [Paid,Nat.add_assoc] using k

private theorem force_three (w : Setup es L R t) (three : R.length = 3)
    (bad : ¬ Paid es L R t) : Forced es L R t := by
  intro M m
  apply (allocation_bound w m).2
  rw [three]
  unfold Paid at bad
  omega

private theorem paid_links (w : Setup es L [a,b,c] t)
    (ab : Points es L a b) (ac : Points es L a c) (bc : Points es L b c)
    (ok : ¬path c a es ∨ path b a es ∨ path c b es) : Paid es L [a,b,c] t := by
  obtain ⟨_,e⟩ := ab
  obtain ⟨_,f⟩ := ac
  obtain ⟨_,g⟩ := bc
  obtain ⟨_,_,h⟩ := Gate.build w e f g (by grind)
  exact paid_three (certificate_bound w h e.rev f.rev g.rev)

private theorem ahead {u v : History} {i p : Nat} (hf : fresh es)
    (pre : List.IsPrefix ab es) (hp : (p,a) ∈ ab)
    (eq : es = u ++ (p,a)::v) (ip : path i p u) : path i a ab := by
  obtain ⟨s,e⟩ := pre
  have small := earlier_prefix (e.symm ▸ hf) (e.trans eq) hp
  exact pathMono small (join_path ip (pathOfEdge List.mem_cons_self))

/-- Refine the first link as in Gate.order_bound, retaining its certificate
before summing any degrees of ordinary rows. -/
private theorem paid_order (w : Setup es L [a,b,c] t)
    (ab' : Arrow es L a b) (ac' : Arrow es L a c) (bc' : Arrow es L b c) :
    Paid es L [a,b,c] t := by
  obtain ⟨ab,e,_,send⟩ := ab'
  obtain ⟨ac,f,late,_⟩ := ac'
  obtain ⟨bc,g,_⟩ := bc'
  obtain ⟨lab,_,lbc,lcb⟩ := Tour.loose_triple w (D:=[]) (List.Perm.refl _)
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have pass : ∃ early : Bool, Cargo es L a (Parents ab a) (ToB es L b c bc early) ∧
      (early = false → ¬path c b es → ¬path c a ab) := by
    have ia {i} (hi : i ∈ L) : i ≠ a := fun h => (List.nodup_cons.mp lab.nd).1
      (List.mem_cons_of_mem _ (h ▸ hi))
    rcases send with direct | ⟨x,hx,z,r⟩
    · refine ⟨false,?_,fun _ no h => no (direct c (Ne.symm nd.1.2) h)⟩
      intro p _ sel u v eq i hi ip
      exact Or.inl (direct i (ia hi) (ahead w.hf e.pre sel eq ip))
    by_cases hu : Early es L b bc x
    · refine ⟨true,?_,by simp⟩
      intro p hp sel u v eq i hi ip
      rcases enter lab.hc hx hu (r i (ia hi) (ahead w.hf e.pre sel eq ip)) with mem | ext
      · exact Or.inl mem
      exact Or.inr ((control lbc (toC lbc lcb g)).2 i hi ext)
    have hv : Late es L b bc x := by
      obtain ⟨l,s,p,eq,hp,_,back⟩ := z
      exact ⟨l,s,p,eq,hp,fun h => hu ⟨l,s,p,eq,hp,h,back⟩,back⟩
    refine ⟨false,?_,?_⟩
    · intro p hp sel u v eq i hi ip
      rcases enter lab.hc hx hv (r i (ia hi) (ahead w.hf e.pre sel eq ip)) with mem | ext
      · exact Or.inr mem
      exact Or.inl (crosses lbc hi ext)
    · intro _ ncb ca
      have cx : c ≠ x := fun h => (List.nodup_cons.mp lcb.nd).1
        (List.mem_cons_of_mem _ (h.symm ▸ hx))
      exact g.late ncb x hx hv (w.hc c x hx cx (r c (Ne.symm nd.1.2) ca))
  obtain ⟨early,eb,avoid⟩ := pass
  have ban (ne : early ≠ true) (ncb : ¬path c b es) :
      NoSend L es c (Area es L a (fun i => (i,a) ∈ ab ∧ (i,a) ∉ ac)) := by
    rintro i hi ⟨u,v,p,eq,hp,⟨sel,out⟩,back⟩ ci
    have cp := late p hp out u v eq i hi ⟨u,v,p,eq,hp,rfl,back⟩ ci
    exact avoid (by simpa using ne) ncb (ahead w.hf e.pre sel eq (pathOfEdge cp))
  obtain ⟨_,_,h⟩ := build_control w (D:=[]) (List.Perm.refl _) e f g early eb (by
    by_cases hc : path c b es
    · exact .inr (.inr (.inl hc))
    by_cases he : early = true
    · exact .inr (.inr (.inr (.inr (.inl he))))
    exact .inr (.inr (.inr (.inr (.inr (ban he hc))))))
  exact paid_three (certificate_bound w h e.rev f.rev g.rev)

private theorem paid_clear (w : Setup es L [a,b,c] t) (cl : Clear es [a,b,c]) :
    Paid es L [a,b,c] t := by
  obtain ⟨x,y,z,p,cases⟩ := Gate.choose w cl
  have wt := setup_perm w p
  have clr := Gate.clear_perm p cl
  apply paid_perm p
  rcases cases with ⟨ab,ac,bc⟩ | ⟨pivot,ca⟩
  · have nd := (List.nodup_append.mp wt.nd).1
    simp at nd
    obtain ⟨l,f⟩ := ac
    exact paid_links wt ab ⟨l,f⟩ bc
      (.inl fun e => f.rev (clr z (by simp) x (by simp) (Ne.symm nd.1.2) e))
  obtain ⟨_,_,_,_,_,_,h⟩ := Wheel.build wt pivot clr ca
  obtain ⟨_,e⟩ := pivot.ab
  obtain ⟨_,g⟩ := pivot.bc
  obtain ⟨_,f,_⟩ := pivot.ca
  exact paid_three (Wheel.wheel_bound wt h e.rev ca g.rev f.rev)

private theorem paid_covered (w : Setup es L R t) (three : R.length = 3)
    (h : Covered es L R) : Paid es L R t := by
  rcases h with cl | ⟨a,b,c,p,ab,ac,bc⟩ | ⟨a,b,c,p,ca,cb⟩
  · match R with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at three
    | [a,b,c] => exact paid_clear w cl
  · exact paid_perm p (paid_order (setup_perm w p) ab ac bc)
  · have wt := setup_perm w p
    obtain ⟨lab,_,_,_⟩ := Tour.loose_triple wt (D:=[]) (List.Perm.refl _)
    have lba : Loose es L b a :=
      ⟨lab.hi,lab.hf,(List.Perm.swap b a L).nodup lab.nd,lab.ho,lab.hc⟩
    have x := empty_cut (L:=L) ca.2 (.inr ca.1)
    have y := empty_cut (L:=L) cb.2 (.inr cb.1)
    rcases points_total lab lba with e | e
    · exact paid_perm p (paid_links wt e x y (.inr (.inr cb.1)))
    · have q : [b,a,c].Perm R := (List.Perm.swap _ _ _).trans p
      exact paid_perm q (paid_links (setup_perm w q) e y x (.inr (.inr ca.1)))

private theorem not_along (w : Setup es L R t) (bad : ¬ Paid es L R t) :
    ¬ Along es L R := by
  rintro ⟨x,y,z,p,hid,⟨l,h,_⟩,n⟩
  have wt := setup_perm w p
  have forced := force_three wt rfl fun k => bad (paid_perm p k)
  obtain ⟨lab,_,_,_⟩ := Tour.loose_triple wt (D:=[]) (List.Perm.refl _)
  obtain ⟨P,Q,U,E,D,k,avoid⟩ := pair_cut lab h n
  obtain ⟨M,m⟩ := allocate wt
  obtain ⟨u,e⟩ := forced M m
  have xy : x ≠ y := fun eq => n (eq ▸ pathRefl _ _)
  have eq := e.source x ⟨by simp,y,by simp,xy,hid⟩
  subst u
  have top := e.top
  have rest := e.rest y (by simp) xy.symm
  have pay := pair_pay wt m k avoid
  have cost := pair_count_hidden wt k hid
  simp only [List.length_cons,List.length_nil] at top rest
  omega

private theorem paid_residue (r : Residue es L a b c t ab bc ca) : Paid es L [a,b,c] t := by
  have alt : (a,b) ∈ es ∨ bc.length ≤ ab.length := by
    by_cases miss : (a,b) ∈ es
    · exact .inl miss
    exact .inr (Nat.le_of_not_lt fun lt => RA.Early.impossible ⟨r,miss,lt⟩)
  have done {late : Bool} {P Q U W V : Pred} (h : Five.Cert es L a b c late P Q U W V) :
      Paid es L [a,b,c] t := by
    have pay := gate_count (u:=Five.ka late) (v:=2) (z:=Five.kc late) r.setup
      (Five.capacity r h) (Five.point h)
    exact paid_three (Nat.le_trans pay (Nat.add_le_add_right (Five.charge r.setup h) 3))
  obtain ⟨lab,lac,_,_⟩ := Tour.loose_triple (D:=[]) r.setup (List.Perm.refl _)
  have lca : Loose es L c a :=
    ⟨lac.hi,lac.hf,(List.Perm.swap _ _ _).nodup lac.nd,lac.ho,lac.hc⟩
  have e := r.tab.link lab r.first.rev
  have f := r.tca.link lca r.third.rev
  rcases Five.classify r e f with send | ⟨lt,no,send⟩
  · obtain ⟨_,_,_,_,_,h⟩ := Five.assemble (late:=false) r e f send (by simp) (by simp)
    exact done h
  · obtain ⟨ban,avoid⟩ := Five.late_avoid r f alt lt no
    obtain ⟨_,_,_,_,_,h⟩ := Five.assemble (late:=true) r e f send (fun _ => avoid) (fun _ => ban)
    exact done h

/-- Three distinguished rows can consume at most three units above
the total room in ordinary rows, independently of unused ordinary capacity. -/
theorem triple_score (w : Setup es L R t) (three : R.length = 3) (sm : 3 ≤ t) :
    (R.map (deg es)).sum ≤ (L.map (room es R t)).sum + 3 := by
  change Paid es L R t
  apply Classical.byContradiction
  intro bad
  have sharp := force_three w three bad
  have no : ¬ Covered es L R := fun h => bad (paid_covered w three h)
  have one := single_hidden (List.nodup_append.mp w.nd).1 three (sharp_rows w sharp) no
  obtain ⟨a,b,c,p,h,ab,bc,ca,ba,ac,d,e,f⟩ :=
    reverse_cycle w three one (fun x => no (.inr (.inl x))) (not_along w bad)
  have wt := setup_perm w p
  have forced := force_three wt rfl fun k => bad (paid_perm p k)
  have ne : c ≠ b := fun eq => (List.nodup_cons.mp
    (List.nodup_cons.mp (List.nodup_append.mp wt.nd).1).2).1 (by simp [eq])
  have ex : Exposed es [a,b,c] c := ⟨by simp,b,by simp,ne,h⟩
  obtain ⟨l,hl⟩ := ab.time
  obtain ⟨k,hk⟩ := bc.time
  obtain ⟨r,hr⟩ := ca.time
  apply bad
  apply paid_perm p
  apply paid_residue (ab:=l) (bc:=k) (ca:=r)
  refine ⟨wt,sm,?_,?_,h,ab,bc,ca,ba,ac,d,e,f,hl,hk,hr⟩
  · intro M m
    obtain ⟨x,g⟩ := forced M m
    exact (g.source c ex).symm ▸ g
  · exact fun _ hi flex => (flex_limits wt forced hi flex).1 c ex

end RA.Grouped
