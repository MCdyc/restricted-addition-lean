import RestrictedAddition.GateDefs

namespace RA.Gate
open Pair Grouped

variable {es l s : History} {L : List Nat} {a b : Nat}

/-- The cut edge carries the contents of every earlier parent, including
any label that reached that parent before its transfer. -/
theorem cut_cargo {x : Nat} (hf : fresh es) (eq : es = l ++ (a,x)::s) :
    Cargo es L a (Parents l a) (Knows es x) := by
  intro p _ pa u v e i _ ip
  have fl : fresh (l ++ (a,x)::s) := eq ▸ hf
  have sub := earlier_prefix fl (eq.symm.trans e) pa
  have ia : path i a (u ++ [(p,a)]) := join_path ip (pathOfEdge List.mem_cons_self)
  unfold Knows
  rw [eq]
  exact join_path (pathMono sub ia) (pathOfEdge List.mem_cons_self)

/-- No reverse contact later than the cut can occur. A reverse contact
inside a late cone would force one in that suffix. -/
theorem contact_link {x : Nat} (base : Loose es L a b) (rev : (b,a) ∉ es)
    (eq : es = l ++ (a,x)::s) (hx : x = b ∨ x ∈ L ∧ Zone es L b x)
    (last : NoSend L s b (Zone es L a)) : Link es L a b l := by
  refine ⟨⟨(a,x)::s,eq.symm⟩,rev,?_,?_⟩
  · intro hn i hi area bi
    obtain ⟨u,v,p,e,_,np,z,hz,hzA,bz⟩ := area_cross_loose base hn hi area bi
    have fl : fresh (l ++ (a,x)::s) := eq ▸ base.hf
    have pa : (p,a) ∈ l ++ (a,x)::s := by rw [← eq,e]; simp
    have after := (List.mem_append.mp pa).resolve_left np
    have late := later_suffix fl (eq.symm.trans e) after bz
    have ne : (b,z) ≠ (a,x) := by
      intro same
      have ba : b = a := congrArg Prod.fst same
      exact (List.nodup_cons.mp base.nd).1 (List.mem_cons.mpr (.inl ba.symm))
    exact last z hz (area_mono (fun _ _ => trivial) hzA)
      ((List.mem_cons.mp late).resolve_left ne)
  · rcases hx with rfl | ⟨xl,zone⟩
    · exact .inl (cut_cargo base.hf eq)
    · exact .inr ⟨x,xl,zone,cut_cargo base.hf eq⟩

theorem at_contact {x : Nat} (base : Loose es L a b) (rev : (b,a) ∉ es)
    (eq : es = l ++ (a,x)::s) (hx : x = b ∨ x ∈ L ∧ Zone es L b x)
    (last : NoSend L s b (Zone es L a)) : Points es L a b :=
  ⟨l,contact_link base rev eq hx last⟩

theorem direct (base : Loose es L a b) (edge : (a,b) ∈ es) :
    Points es L a b := by
  obtain ⟨l,s,eq⟩ := List.append_of_mem edge
  apply at_contact base (fresh_asymm base.hf (base.hi _ edge) edge) eq (.inl rfl)
  intro z hz zone bz
  have az : a ≠ z := fun h => (List.nodup_cons.mp base.nd).1
    (List.mem_cons_of_mem _ (h.symm ▸ hz))
  apply area_nosend_loose base _ z hz zone
  apply base.hc a z hz az
  rw [eq]
  exact join_path (pathRefl _ l)
    (show path a z ((a,b)::s) from .inr ⟨rfl,pathOfEdge bz⟩)

theorem empty_link (rev : (b,a) ∉ es)
    (h : NoSend L es b (Zone es L a) ∨ path b a es) : Link es L a b [] := by
  refine ⟨⟨es,rfl⟩,rev,?_,.inl ?_⟩
  · intro hn i hi area
    exact (h.resolve_right hn) i hi (area_mono (fun _ _ => trivial) area)
  · intro p _ hp
    exact (List.not_mem_nil hp).elim

theorem empty_cut (rev : (b,a) ∉ es)
    (h : NoSend L es b (Zone es L a) ∨ path b a es) : Points es L a b :=
  ⟨[],empty_link rev h⟩

/-- A direct transfer selects the direction. For an unpaired pair with
neither label reaching the other, use the last contact with either zone. -/
theorem points_total (lab : Loose es L a b) (lba : Loose es L b a) :
    Points es L a b ∨ Points es L b a := by
  by_cases ab : (a,b) ∈ es
  · exact .inl (direct lab ab)
  by_cases ba : (b,a) ∈ es
  · exact .inr (direct lba ba)
  by_cases hba : path b a es
  · exact .inl (empty_cut ba (.inr hba))
  by_cases hab : path a b es
  · exact .inr (empty_cut ab (.inr hab))
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = a ∧ Zone es L b e.2) ∨ (e.1 = b ∧ Zone es L a e.2))
  rcases last_match contact es with no | ⟨l,s,⟨v,x⟩,eq,⟨hx,h⟩,last⟩
  · exact .inl (empty_cut ba (.inl fun i hi area bi => no _ bi ⟨hi,.inr ⟨rfl,area⟩⟩))
  · change v = a ∧ _ ∨ v = b ∧ _ at h
    rcases h with ⟨rfl,hb⟩ | ⟨rfl,ha⟩
    · exact .inl (at_contact lab ba eq (.inr ⟨hx,hb⟩)
        fun i hi area bi => last _ bi ⟨hi,.inr ⟨rfl,area⟩⟩)
    · exact .inr (at_contact lba ab eq (.inr ⟨hx,ha⟩)
        fun i hi area ai => last _ ai ⟨hi,.inl ⟨rfl,area⟩⟩)

end RA.Gate
