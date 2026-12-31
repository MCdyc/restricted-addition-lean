import RestrictedAddition.GatePivot

namespace RA.Gate
open Pair Grouped

variable {es l s : History} {L R : List Nat} {a b p : Nat}

private theorem distinct (w : Loose es L a b) : a ≠ b := by
  intro e
  exact (List.nodup_cons.mp w.nd).1 (List.mem_cons.mpr (.inl e))

/-- In an event-free suffix, a contact from b into a late cone of a
would either be witnessed by its root event, or follow a direct a → b. -/
theorem last_miss (w : Loose es L a b) (ca : a ∈ R) (cb : b ∈ R) (cl : Clear es R)
    (pre : es = l ++ s) (free : EventFree es L R s) (rev : (b,a) ∉ es) :
    Miss es L a b l := by
  intro i hi area bi
  have ne := distinct w
  have late {u v : History} {j : Nat} (e : es = u ++ (j,a)::v)
      (nj : (j,a) ∉ l) : (j,a) ∈ s := by
    have mem : (j,a) ∈ l ++ s := by rw [← pre,e]; simp
    exact (List.mem_append.mp mem).resolve_left nj
  by_cases ab : (a,b) ∈ es
  · have hn : ¬path b a es := fun h => rev (cl b cb a ca ne.symm h)
    obtain ⟨u,v,j,e,_,nj,z,hz,hA,bz⟩ := area_cross_loose w hn hi area bi
    have fs : fresh (l ++ s) := pre ▸ w.hf
    have after := later_suffix fs (pre.symm.trans e) (late e nj) bz
    have before : (a,b) ∈ l := by
      rw [pre] at ab
      exact (List.mem_append.mp ab).resolve_right (fun h =>
        free (a,b) h ⟨a,ca,b,cb,ne,rfl,.inl rfl⟩)
    have az : a ≠ z := fun h => (List.nodup_cons.mp w.nd).1
      (List.mem_cons_of_mem _ (h.symm ▸ hz))
    apply area_nosend_loose w _ z hz hA
    apply w.hc a z hz az
    rw [pre]
    exact join_path (pathOfEdge before) (pathOfEdge after)
  · obtain ⟨u,v,j,e,jl,nj,back⟩ := area
    have hit : Hit es L b a j := ⟨jl,i,hi,⟨u,v,j,e,jl,rfl,back⟩,bi⟩
    exact free (j,a) (late e nj) ⟨b,cb,a,ca,ne.symm,rfl,.inr ⟨rev,ab,hit⟩⟩

/-- A hit on the last soft event gives an actual contact strictly after
the root transfer. Use the prefix before this contact for the link. -/
theorem last_soft (w : Loose es L a b) (u : Loose es L b a)
    (ca : a ∈ R) (cb : b ∈ R) (cl : Clear es R)
    (eq : es = l ++ (p,b)::s) (free : EventFree es L R s)
    (ab : (a,b) ∉ es) (ba : (b,a) ∉ es) (hit : Hit es L a b p) :
    ∃ k : History, Link es L a b k ∧ List.IsPrefix (l++[(p,b)]) k ∧
      ∃ x ∈ L, Root es L b p x ∧ (a,x) ∈ es ∧ Cargo es L a (Parents k a) (Knows es x) := by
  obtain ⟨_,i,hi,root,ai⟩ := hit
  have hn : ¬path a b es := fun h => ab (cl a ca b cb (distinct w) h)
  obtain ⟨r,t,j,e,_,jp,x,hx,hroot,ax⟩ := area_cross_loose u hn hi root ai
  change j = p at jp
  subst j
  have fl : fresh (l ++ (p,b)::s) := eq ▸ w.hf
  have after := later_suffix fl (eq.symm.trans e) List.mem_cons_self ax
  have xb : x ≠ b := fun h => (List.nodup_cons.mp u.nd).1
    (List.mem_cons_of_mem _ (h ▸ hx))
  have axs : (a,x) ∈ s := (List.mem_cons.mp after).resolve_left (by simp [xb])
  obtain ⟨r',t',h⟩ := List.append_of_mem axs
  let k := (l ++ [(p,b)]) ++ r'
  have cut : es = k ++ (a,x)::t' := by rw [eq,h]; simp [k]
  have fs : EventFree es L R ((a,x)::t') := by
    intro g hg
    exact free g (by rw [h]; exact List.mem_append.mpr (.inr hg))
  have cargo : Cargo es L a (Parents k a) (Knows es x) := cut_cargo w.hf cut
  have zone : Zone es L b x := area_mono (fun _ _ => trivial) hroot
  refine ⟨k,⟨⟨_,cut.symm⟩,ba,fun _ => last_miss w ca cb cl cut fs ba,
    .inr ⟨x,hx,zone,cargo⟩⟩,⟨r',rfl⟩,x,hx,hroot,?_,cargo⟩
  rw [cut]
  simp

end RA.Gate
