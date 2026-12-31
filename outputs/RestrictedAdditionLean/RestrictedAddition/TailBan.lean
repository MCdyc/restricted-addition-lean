import RestrictedAddition.TailRegions

namespace RA.Tail
open Pair Gate Grouped

variable {es l s : History} {L : List Nat} {a b c d t : Nat}

private theorem no_late {x : Nat} (da : Loose es L d a) (dx : Loose es L d x)
    (eq : es = l ++ (d,a)::s) (ax : (a,x) ∈ es) (ndx : ¬path d x es)
    (nxd : ¬path x d es) (ma : Miss es L d a l) : Miss es L d x l := by
  have first : (a,x) ∈ l := by
    rw [eq] at ax
    apply (List.mem_append.mp ax).resolve_right
    intro after
    have da' : d ≠ a := da.hi _ (show (d,a) ∈ es by rw [eq]; simp)
    have later := (List.mem_cons.mp after).resolve_left (by simp [da'.symm])
    apply ndx
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path d x ((d,a)::s) from .inr ⟨rfl,pathOfEdge later⟩)
  intro i hi area xi
  obtain ⟨u,r,p,root,_,np,z,hz,late,xz⟩ := area_cross_loose dx nxd hi area xi
  have fl : fresh (l ++ (d,a)::s) := eq ▸ da.hf
  have mem : (p,d) ∈ l ++ (d,a)::s := by rw [← eq,root]; simp
  have send := later_suffix fl (eq.symm.trans root) ((List.mem_append.mp mem).resolve_left np) xz
  have away : a ≠ z := fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp da.nd).2).1 (e.symm ▸ hz)
  apply ma z hz late
  apply da.hc a z hz away
  rw [eq]
  exact join_path (pathOfEdge first) (pathOfEdge send)

/-- Both A transfers precede D → A, so neither recipient can send
    into a D cone rooted later than this transfer. -/
theorem late_bans (w : Setup es L [a,b,c,d] t) (cl : Clear es [a,b,c,d])
    (ch : Shape es a b c d) (eq : es = l ++ (d,a)::s) :
    Miss es L d b l ∧ Miss es L d c l := by
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have da := Outer.loose w hd ha (Ne.symm nd.1.2.2)
  have db := Outer.loose w hd hb (Ne.symm nd.2.1.2)
  have dc := Outer.loose w hd hc (Ne.symm nd.2.2)
  have nad := Outer.no_back w cl hd ha ch.da
  have atd : AtTime es L d a l := ⟨a,s,eq,.inl rfl⟩
  have ma := (atd.link da (fun e => nad (pathOfEdge e))).late nad
  exact ⟨no_late da db eq ch.ab
      (fun p => ch.db (cl d hd b hb (Ne.symm nd.2.1.2) p))
      (fun p => ch.bd (cl b hb d hd nd.2.1.2 p)) ma,
    no_late da dc eq ch.ac
      (fun p => ch.dc (cl d hd c hc (Ne.symm nd.2.2) p))
      (fun p => ch.cd (cl c hc d hd nd.2.2 p)) ma⟩

end RA.Tail

