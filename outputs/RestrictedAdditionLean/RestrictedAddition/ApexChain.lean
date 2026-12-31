import RestrictedAddition.ApexLate

namespace RA.Apex
open Pair Grouped Gate

variable {es l s : History} {L : List Nat} {b c d : Nat} {S T X Y : Pred} {db : Bool}

/-- The missing pair forced in one direction has a genuine contact. -/
theorem forced_contact (cd : Loose es L c d) (ec : (c,d) ∉ es)
    (ed : (d,c) ∉ es) (blocked : ¬path d c es) (rev : ¬Points es L d c) :
    ∃ k r x, es = k ++ (c,x)::r ∧ x ∈ L ∧ Zone es L d x ∧ Miss es L c d k := by
  have dc : Loose es L d c :=
    ⟨cd.hi,cd.hf,(List.Perm.swap d c L).nodup cd.nd,cd.ho,cd.hc⟩
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = d ∧ Zone es L c e.2) ∨ (e.1 = c ∧ Zone es L d e.2))
  rcases last_match contact es with none | ⟨l,r,⟨v,x⟩,cut,⟨hx,h⟩,final⟩
  · exact (rev (empty_cut ec (.inl fun i hi z ci => none _ ci ⟨hi,.inr ⟨rfl,z⟩⟩))).elim
  change v = d ∧ Zone es L c x ∨ v = c ∧ Zone es L d x at h
  rcases h with ⟨vd,zc⟩ | ⟨vc,zd⟩
  · subst v
    exact (rev (at_contact dc ec cut (.inr ⟨hx,zc⟩)
      fun i hi z ci => final _ ci ⟨hi,.inr ⟨rfl,z⟩⟩)).elim
  subst v
  have link := contact_link cd ed cut (.inr ⟨hx,zd⟩)
    (fun i hi z di => final _ di ⟨hi,.inl ⟨rfl,z⟩⟩)
  exact ⟨l,r,x,cut,hx,zd,link.late blocked⟩

/-- The two groups at a direct edge are kept explicit for the
additional exclusion at the later inputs of b. -/
private theorem duo (base : Loose es L b c) (eq : es = l ++ (b,c)::s)
    (no : ¬path c b es) :
    Side.Duo es L b c (Gate.Early es L b l) (Late es L b l) := by
  have bc : (b,c) ∈ es := by rw [eq]; simp
  have ne : b ≠ c := base.hi _ bc
  have link : Link es L b c l := by
    apply contact_link base (fresh_asymm base.hf ne bc) eq (.inl rfl)
    intro z hz area cz
    have bz : b ≠ z := fun h =>
      (List.nodup_cons.mp base.nd).1 (List.mem_cons_of_mem _ (h.symm ▸ hz))
    apply area_nosend_loose base _ z hz area
    apply base.hc b z hz bz
    rw [eq]
    exact join_path (pathRefl _ l)
      (show path b z ((b,c)::s) from .inr ⟨rfl,pathOfEdge cz⟩)
  have info := Gate.control (L:=L) base (cut_cargo base.hf eq)
  refine ⟨?_,info.2,?_,?_,link.late no⟩
  · intro i hi edge
    by_cases early : (i,b) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · exact fun _ hi ext => crosses base hi ext
  · rintro i hi (h | h) <;> exact area_nosend_loose base _ i hi h

private theorem cover (es : History) (L : List Nat) (d : Nat) (k : History) :
    ∀ i ∈ L, Zone es L d i → Gate.Early es L d k i ∨ Late es L d k i := by
  rintro i _ ⟨j,r,p,eq,hp,_,walk⟩
  by_cases early : (p,d) ∈ k
  · exact .inl ⟨j,r,p,eq,hp,early,walk⟩
  · exact .inr ⟨j,r,p,eq,hp,early,walk⟩

private theorem last_info (dB : Loose es L d b)
    (pass : Cargo es L d (Parents l d) (ToB es b c db S T)) (mb : Miss es L d b l) :
    Last es L b c d db S T (Gate.Early es L d l) (Late es L d l) := by
  have info := control dB pass
  refine ⟨?_,info.2,fun _ hi ext => crosses dB hi ext,?_,mb⟩
  · intro i hi edge
    by_cases early : (i,d) ∈ l
    · exact .inl (info.1 i hi edge early)
    · exact .inr ⟨area_parents hi early edge,pathOfEdge edge⟩
  · rintro i hi (h|h) <;> exact area_nosend_loose dB _ i hi h

theorem chain (bc : Loose es L b c) (bd : Loose es L b d) (dc : Loose es L d c)
    (edge : (b,c) ∈ es) (cb : ¬path c b es) (bn : ¬path b d es) (cn : ¬path c d es)
    (dn : ¬path d b es) (rev : ¬Points es L b d) :
    ∃ db S T X Y, Side.Duo es L b c S T ∧ (db = false → NoSend L es d T) ∧
      Last es L b c d db S T X Y ∧ (db = true → NoSend L es c Y) ∧
      (∀ i ∈ L, Zone es L d i → X i ∨ Y i) := by
  obtain ⟨l,s,cut⟩ := List.append_of_mem edge
  have bb := duo bc cut cb
  have dB : Loose es L d b :=
    ⟨bd.hi,bd.hf,(List.Perm.swap d b L).nodup bd.nd,bd.ho,bd.hc⟩
  have db0 : (d,b) ∉ es := fun e => dn (pathOfEdge e)
  have bd0 : (b,d) ∉ es := fun e => bn (pathOfEdge e)
  rcases reverse_cut bd dc cut db0 bn cn dn rev with no | ⟨k,r,x,eq,hx,tx,mb,mc⟩
  · obtain ⟨k,r,x,eq,hx,z,mb⟩ := forced_contact dB db0 bd0 bn rev
    have dx : (d,x) ∈ es := by rw [eq]; simp
    have sx := (cover es L b l x hx z).resolve_right (fun tx => no x hx tx dx)
    refine ⟨false,_,_,_,_,bb,fun _ => no,last_info dB ?_ mb,
        fun h => (Bool.noConfusion h),cover es L d k⟩
    intro p hp sel u v e i hi ip
    have reach := cut_cargo bd.hf eq p hp sel u v e i hi ip
    exact (enter bd.hc hx sx reach).imp_right (bb.ev i hi)
  · refine ⟨true,_,_,_,_,bb,fun h => (Bool.noConfusion h),last_info dB ?_ mb,
        fun _ => mc,cover es L d k⟩
    intro p hp sel u v e i hi ip
    have reach := cut_cargo bd.hf eq p hp sel u v e i hi ip
    exact (enter bd.hc hx tx reach).imp_right (bb.ew i hi)

end RA.Apex
