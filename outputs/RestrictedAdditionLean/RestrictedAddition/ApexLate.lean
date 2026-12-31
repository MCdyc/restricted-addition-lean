import RestrictedAddition.ApexRegions

namespace RA.Apex
open Pair Grouped Gate

variable {es l s : History} {L : List Nat} {b c d : Nat}

private theorem miss_suffix (bd : Loose es L b d) (hn : ¬path d b es)
    (split : es = l ++ s) (no : NoSend L s d (Late es L b l)) :
    Miss es L b d l := by
  intro i hi lt di
  obtain ⟨u,v,p,eq,_,np,z,hz,area,dz⟩ := area_cross_loose bd hn hi lt di
  have fl : fresh (l ++ s) := split ▸ bd.hf
  have mem : (p,b) ∈ l ++ s := by rw [← split,eq]; simp
  exact no z hz area (later_suffix fl (split.symm.trans eq)
    ((List.mem_append.mp mem).resolve_left np) dz)

/-- Either d misses every late cone of b, or d makes a contact with
    one of these cones after b → c. After the latter contact no further
    transfer from b into the d zone is possible. -/
theorem reverse_cut (bd : Loose es L b d) (dc : Loose es L d c)
    (cut : es = l ++ (b,c)::s)
    (db : (d,b) ∉ es) (bn : ¬path b d es) (cn : ¬path c d es)
    (dn : ¬path d b es) (rev : ¬Points es L b d) :
    NoSend L es d (Late es L b l) ∨
      ∃ k r x, es = k ++ (d,x)::r ∧ x ∈ L ∧ Late es L b l x ∧
        Miss es L d b k ∧ Miss es L d c k := by
  let contact := fun e : Edge => e.2 ∈ L ∧
    ((e.1 = b ∧ Zone es L d e.2) ∨ (e.1 = d ∧ Late es L b l e.2))
  have ne : b ≠ d := fun h => (List.nodup_cons.mp bd.nd).1 (by simp [h])
  have bl : b ∉ L := fun h => (List.nodup_cons.mp bd.nd).1 (List.mem_cons_of_mem _ h)
  rcases last_match contact ((b,c)::s) with none | ⟨u,r,⟨v,x⟩,eq,⟨hx,h⟩,final⟩
  · left
    exact miss_suffix bd dn cut (fun i hi late di => none _ di ⟨hi,.inr ⟨rfl,late⟩⟩)
  let k := l ++ u
  have split : es = k ++ (v,x)::r := by rw [cut,eq]; simp [k]
  change v = b ∧ Zone es L d x ∨ v = d ∧ Late es L b l x at h
  rcases h with ⟨vb,zone⟩ | ⟨vd,late⟩
  · subst v
    exfalso
    apply rev
    refine ⟨k,⟨⟨_,split.symm⟩,db,?_,.inr ⟨x,hx,zone,cut_cargo bd.hf split⟩⟩⟩
    intro hn
    apply miss_suffix bd hn split
    intro i hi late di
    have post := (List.mem_cons.mp di).resolve_left (by simp [Ne.symm ne])
    have lt : Late es L b l i :=
      area_mono (I:=fun p => (p,b) ∉ k)
        (fun _ h e => h (List.mem_append.mpr (.inl e))) late
    exact final _ post ⟨hi,.inr ⟨rfl,lt⟩⟩
  subst v
  have before : (b,c) ∈ k := by
    apply List.mem_append.mpr ∘ Or.inr
    cases u with
    | nil => simp at eq; exact (ne eq.1.1).elim
    | cons e us =>
      have be := (List.cons.inj eq).1
      exact List.mem_cons.mpr (.inl be)
  have db' : Loose es L d b :=
    ⟨bd.hi,bd.hf,(List.Perm.swap d b L).nodup bd.nd,bd.ho,bd.hc⟩
  have mb : Miss es L d b k := by
    apply miss_suffix db' bn split
    intro i hi lt bi
    have post := (List.mem_cons.mp bi).resolve_left (by simp [ne])
    exact final _ post ⟨hi,.inl ⟨rfl,area_mono (fun _ _ => trivial) lt⟩⟩
  refine .inr ⟨k,r,x,split,hx,late,mb,?_⟩
  apply miss_suffix dc cn split
  intro i hi lt ci
  apply mb i hi lt
  apply bd.hc b i hi (fun e => bl (e.symm ▸ hi))
  rw [split]
  exact join_path (pathOfEdge before) (pathOfEdge ci)

end RA.Apex
