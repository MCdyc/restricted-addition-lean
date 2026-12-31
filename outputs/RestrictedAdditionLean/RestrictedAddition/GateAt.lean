import RestrictedAddition.GateAlternative
import RestrictedAddition.GateLast

namespace RA.Gate
open Pair Grouped

variable {es l s : History} {L R : List Nat} {a b c t p : Nat}

private theorem reverse_loose (w : Loose es L a b) : Loose es L b a :=
  ⟨w.hi,w.hf,(List.Perm.swap b a L).nodup w.nd,w.ho,w.hc⟩

/-- A direct call ending at a different exceptional row must precede
    the last event. -/
private theorem before_event {x y : Nat} (hx : x ∈ R) (hy : y ∈ R) (xy : x ≠ y)
    (yb : y ≠ b) (eq : es = l ++ (p,b)::s) (free : EventFree es L R s)
    (e : (x,y) ∈ es) : (x,y) ∈ l := by
  rw [eq] at e
  apply (List.mem_append.mp e).resolve_right
  intro late
  have mem := (List.mem_cons.mp late).resolve_left (by simp [yb])
  exact free _ mem ⟨x,hx,y,hy,xy,rfl,.inl rfl⟩

/-- Moving a cut one edge earlier has no effect on a cone whose
    receiving vertex is distinct from that edge's target. -/
private theorem miss_before {d : Nat} (base : Loose es L a d) (ha : a ∈ R) (hd : d ∈ R)
    (cl : Clear es R) (ab : a ≠ b) (eq : es = l ++ (p,b)::s)
    (free : EventFree es L R s) (rev : (d,a) ∉ es) : Miss es L a d l := by
  have pre : es = (l++[(p,b)]) ++ s := by simp [eq]
  intro i hi area
  apply last_miss base ha hd cl pre free rev i hi
  apply area_mono _ area
  intro j hj
  simp [ab,hj]

/-- If a hits the cone rooted at p without reaching b, a contact
    with this cone occurs after p → b. An earlier sender to a
    consequently contacts the same cone. -/
private theorem inherit_contact {z : Nat}
    (base : Loose es L b a) (eq : es = l ++ (p,b)::s) (hn : ¬path a b es)
    (hit : Hit es L a b p) (zl : z ∉ L) (za : (z,a) ∈ l) :
    ∃ i ∈ L, Root es L b p i ∧ (z,i) ∈ es := by
  obtain ⟨_,x,hx,root,ax⟩ := hit
  obtain ⟨u,v,j,e,_,jp,i,hi,area,ai⟩ := area_cross_loose base hn hx root ax
  change j = p at jp
  subst j
  have hf : fresh (l ++ (p,b)::s) := eq ▸ base.hf
  have after := later_suffix hf (eq.symm.trans e) List.mem_cons_self ai
  refine ⟨i,hi,area,base.hc z i hi (fun ne => zl (ne.symm ▸ hi)) ?_⟩
  rw [eq]
  exact join_path (pathOfEdge za) (pathOfEdge after)

/-- If c does not point to b it cannot hit the last root of b.
    A direct b → c before this event would bring b back into its own
    forbidden cone. Otherwise a hit itself would supply the link. -/
private theorem root_miss (lbc : Loose es L b c) (hb : b ∈ R) (hc : c ∈ R)
    (ne : b ≠ c) (cl : Clear es R) (eq : es = l ++ (p,b)::s)
    (free : EventFree es L R s) (ncb : ¬Points es L c b) (pl : p ∈ L) :
    NoSend L es c (Root es L b p) := by
  have lcb := reverse_loose lbc
  have cb : (c,b) ∉ es := fun h => ncb (direct lcb h)
  intro i hi root ci
  have hit : Hit es L c b p := ⟨pl,i,hi,root,ci⟩
  by_cases bc : (b,c) ∈ es
  · have hn : ¬path c b es := fun h => cb (cl c hc b hb ne.symm h)
    have bl : b ∉ L := fun h => (List.nodup_cons.mp lbc.nd).1 (List.mem_cons_of_mem _ h)
    obtain ⟨j,hj,z,bj⟩ := inherit_contact lbc eq hn hit bl
      (before_event hb hc ne ne.symm eq free bc)
    exact area_nosend_loose lbc _ j hj z bj
  · obtain ⟨k,link,_⟩ := last_soft lcb lbc hc hb cl eq free cb bc hit
    exact ncb ⟨k,link⟩

/-- Choose an order with all three links when possible. In the remaining
    cyclic orientation, the last event supplies the extra witness. -/
theorem at_event (w : Setup es L [a,b,c] t) (cl : Clear es [a,b,c])
    (eq : es = l ++ (p,b)::s) (free : EventFree es L [a,b,c] s)
    (hit : p = a ∨ ((a,b) ∉ es ∧ (b,a) ∉ es ∧ Hit es L a b p)) :
    ∃ x y z, [x,y,z].Perm [a,b,c] ∧
      ((Points es L x y ∧ Points es L x z ∧ Points es L y z) ∨
        (Pivot es L x y z ∧ (z,x) ∉ es)) := by
  obtain ⟨lab,lac,lbc,lcb⟩ := Tour.loose_triple (D:=[]) w (List.Perm.refl _)
  have lba := reverse_loose lab
  have lca := reverse_loose lac
  have ha : a ∈ [a,b,c] := by simp
  have hb : b ∈ [a,b,c] := by simp
  have hc : c ∈ [a,b,c] := by simp
  have nd := (List.nodup_append.mp w.nd).1
  simp at nd
  have edge : (p,b) ∈ es := by rw [eq]; simp
  have ab : Points es L a b := by
    rcases hit with rfl | ⟨nab,nba,z⟩
    · exact direct lab edge
    · obtain ⟨k,link,_⟩ := last_soft lab lba ha hb cl eq free nab nba z
      exact ⟨k,link⟩
  by_cases cb : Points es L c b
  · have perm : [a,c,b].Perm [a,b,c] := (List.Perm.swap b c []).cons a
    rcases points_total lac lca with ac | ca
    · exact ⟨a,c,b,perm,.inl ⟨ac,ab,cb⟩⟩
    · exact ⟨c,a,b,(List.Perm.swap a c [b]).trans perm,.inl ⟨ca,cb,ab⟩⟩
  have bc := (points_total lbc lcb).resolve_right cb
  refine ⟨a,b,c,List.Perm.refl _,?_⟩
  by_cases ac : Points es L a c
  · exact .inl ⟨ab,ac,bc⟩
  have na : (a,c) ∉ es := fun e => ac (direct lac e)
  have avoid := root_miss lbc hb hc nd.2 cl eq free cb
  have nc : (c,a) ∉ es := by
    intro ca
    have before := before_event hc ha (Ne.symm nd.1.2) nd.1.1 eq free ca
    rcases hit with rfl | ⟨nab,_,z⟩
    · apply cb
      apply direct lcb
      apply cl c hc b hb (Ne.symm nd.2)
      rw [eq]
      exact join_path (pathOfEdge before) (pathOfEdge List.mem_cons_self)
    · have hn : ¬path a b es := fun h => nab (cl a ha b hb nd.1.1 h)
      have cL : c ∉ L := fun h => (List.nodup_cons.mp lca.nd).1 (List.mem_cons_of_mem _ h)
      obtain ⟨i,hi,root,ci⟩ := inherit_contact lba eq hn z cL before
      exact avoid z.1 i hi root ci
  have ca := (soft_total lca lac nc na).resolve_right (by
    rintro ⟨k,link,_⟩
    exact ac ⟨k,link⟩)
  have miss := miss_before lac ha hc cl nd.1.1 eq free nc
  refine .inr ⟨⟨ab,bc,ca,?_⟩,nc⟩
  rcases hit with rfl | ⟨nab,nba,z⟩
  · have rev := fresh_asymm w.hf nd.1.1 edge
    have cargo := cut_cargo w.hf eq (L:=L)
    exact ⟨l,⟨⟨_,eq.symm⟩,rev,fun _ => miss_before lab ha hb cl nd.1.1 eq free rev,
      .inl cargo⟩,miss,.inl cargo⟩
  · obtain ⟨k,link,pk,x,hx,root,_,cargo⟩ := last_soft lab lba ha hb cl eq free nab nba z
    refine ⟨k,link,?_,.inr ⟨p,avoid z.1,x,hx,root,cargo⟩⟩
    intro i hi area
    apply miss i hi
    apply area_mono _ area
    intro j late before
    exact late (pk.subset (List.mem_append.mpr (.inl before)))

end RA.Gate

