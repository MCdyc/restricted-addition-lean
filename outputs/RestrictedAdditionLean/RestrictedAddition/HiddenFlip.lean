import RestrictedAddition.HiddenUnlock

namespace RA

/-- If the hidden direction is already paired in reverse, one can
first remove that edge. In the absence of an alternate decreasing return,
reinsert the pair in its hidden direction without increasing any row.
An ascending return is the only way the old direction can survive. -/
theorem flip_hidden {V : List Nat} {es : History} {x v : Nat}
    (hi : inside V es) (hf : fresh es) (back : (v,x) ∈ es)
    (na : (x,v) ∉ es) (hp : path x v es)
    (nr : ¬path v x (es.erase (v,x)).reverse) :
    ∃ fs : History, fs.Perm ((x,v) :: es.erase (v,x)) ∧
      fs.length = es.length ∧ inside V fs ∧ fresh fs ∧
      (∀ i j, path i j fs → path i j es) ∧
      (path v x fs → path v x (es.erase (v,x))) := by
  obtain ⟨hv,hx,ne⟩ := hi _ back
  have sub : (es.erase (v,x)).Sublist es := List.erase_sublist
  have ins : inside V (es.erase (v,x)) := fun e he => hi e (sub.subset he)
  have uniq : fresh (es.erase (v,x)) := List.Pairwise.sublist sub hf
  have nd : es.Nodup := List.Pairwise.imp (fun h => h.1) hf
  have free : ¬adj (es.erase (v,x)) x v :=
    fun ab => ab.elim (fun e => na (sub.subset e)) nd.not_mem_erase
  obtain ⟨fs,p,i,f,c⟩ := insert_of_no_reverse ins uniq hx hv (Ne.symm ne) free nr
  refine ⟨fs,p,?_,i,f,?_,?_⟩
  · rw [p.length_eq,List.length_cons,List.length_erase_of_mem back]
    have hpos : 0 < es.length := List.length_pos_of_mem back
    omega
  · intro a b h
    rcases c a b h with old | ⟨rfl,rfl⟩
    · exact pathMono sub old
    · exact hp
  · exact fun h => (c v x h).resolve_right (fun z => ne z.1)

end RA
