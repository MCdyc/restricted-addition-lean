import RestrictedAddition.MissingSeeds
import RestrictedAddition.MissingEdit
import RestrictedAddition.RemainingMissing

namespace RA.MissingHunt

private theorem first_send {es : History} {x y : Nat} (ne : x ≠ y) (h : path x y es) :
    ∃ l i s, es = l ++ (x,i)::s ∧ path i y s := by
  induction es with
  | nil => exact (ne h).elim
  | cons e es ih =>
    rcases h with h | ⟨eq,r⟩
    · obtain ⟨l,i,s,cut,p⟩ := ih h
      exact ⟨e::l,i,s,by rw [cut]; rfl,p⟩
    · exact ⟨[],e.2,es,by simp [eq],r⟩

theorem clear_seed {es : History} (h : NoLongR es) : Gate.Clear es [0,1,2] := by
  intro x hx y hy ne p
  obtain ⟨l,i,s,cut,q⟩ := first_send ne p
  by_cases eq : i = y
  · subst i
    rw [cut]
    simp
  obtain ⟨m,j,r,cut2,w⟩ := first_send eq q
  simp at hx hy
  exact (h x y i j (by omega) (by omega) l m r (by rw [cut,cut2]) w).elim

theorem NoneSeed.by_clear : NoneSeed.g.length ≤ unitBound 10 4 := by
  obtain ⟨hi,hf,exc,_,_,_,_,_,_,_,hr,h⟩ := NoneSeed.tight
  exact uniform_clear_three (by decide) hi hf hr (by rw [exc]; rfl) (by rw [exc]; exact clear_seed h)

theorem OneSeed.by_clear : OneSeed.g.length ≤ unitBound 10 4 := by
  obtain ⟨hi,hf,exc,_,_,_,_,_,_,_,hr,h⟩ := OneSeed.tight
  exact uniform_clear_three (by decide) hi hf hr (by rw [exc]; rfl) (by rw [exc]; exact clear_seed h)

theorem ForkSeed.by_clear : ForkSeed.g.length ≤ unitBound 10 5 := by
  obtain ⟨hi,hf,exc,_,_,_,_,_,_,_,hr,h⟩ := ForkSeed.tight
  exact uniform_clear_three (by decide) hi hf hr (by rw [exc]; rfl) (by rw [exc]; exact clear_seed h)

theorem JoinSeed.by_clear : JoinSeed.g.length ≤ unitBound 10 5 := by
  obtain ⟨hi,hf,exc,_,_,_,_,_,_,_,hr,h⟩ := JoinSeed.tight
  exact uniform_clear_three (by decide) hi hf hr (by rw [exc]; rfl) (by rw [exc]; exact clear_seed h)

theorem ChainSeed.by_clear : ChainSeed.g.length ≤ unitBound 10 5 := by
  obtain ⟨hi,hf,exc,_,_,_,_,_,_,_,hr,h⟩ := ChainSeed.tight
  exact uniform_clear_three (by decide) hi hf hr (by rw [exc]; rfl) (by rw [exc]; exact clear_seed h)

end RA.MissingHunt
