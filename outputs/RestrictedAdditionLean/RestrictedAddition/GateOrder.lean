import RestrictedAddition.GateStrict
import RestrictedAddition.GateFinish

namespace RA.Gate
open Pair Grouped
variable {es ab ac bc : History} {L : List Nat} {a b c t : Nat}

private theorem ahead {u v : History} {i p : Nat} (hf : fresh es)
    (pre : List.IsPrefix ab es) (hp : (p,a) ∈ ab)
    (eq : es = u ++ (p,a)::v) (ip : path i p u) : path i a ab := by
  obtain ⟨s,e⟩ := pre
  have small := earlier_prefix (e.symm ▸ hf) (e.trans eq) hp
  exact pathMono small (join_path ip (pathOfEdge List.mem_cons_self))

theorem order_bound (w : Setup es L [a,b,c] t) (sm : 3 ≤ t+1)
    (ab' : Arrow es L a b) (ac' : Arrow es L a c) (bc' : Arrow es L b c) :
    (([a,b,c]++L).map (deg es)).sum ≤ unitBound (3+L.length) (t+1) := by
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
  exact finish w sm (certificate_bound w h e.rev f.rev g.rev)

end RA.Gate
