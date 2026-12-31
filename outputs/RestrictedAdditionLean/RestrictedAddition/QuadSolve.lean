import RestrictedAddition.QuadVec

namespace RA.Quad

variable {S T P : Space}

/-- Keep the prescribed leading coordinates on the S component as
    the remaining columns are eliminated in S + T. -/
private def Decomp (S T P : Space) (x : Vec) : Prop :=
  ∃ v, S v ∧ P v ∧ ∃ y, T y ∧ x = v + y

private theorem seed {x : Vec} (t : Closed T) (sx : S x) (p : P x) :
    Decomp S T P x :=
  ⟨x,sx,p,0,t.zero,by ext <;> simp [Rat.add_zero]⟩

private theorem adjust {x z : Vec} (s : Closed S) (t : Closed T)
    (h : Decomp S T P x) (hz : S z ∨ T z) (q : Rat)
    (keep : ∀ v, P v → P (v + sm q z)) : Decomp S T P (x + sm q z) := by
  obtain ⟨v,sv,pv,y,ty,rfl⟩ := h
  rcases hz with a | b
  · exact ⟨_,s.add sv (s.scale q a),keep v pv,y,ty,by ext <;> simp <;> grind⟩
  · exact ⟨v,sv,pv,_,t.add ty (t.scale q b),by ext <;> simp <;> grind⟩

private theorem finish {x e : Vec} (h : Decomp S T P x) (he : x = e) :
    ∃ v, S v ∧ P v ∧ (∀ U : Space, Closed U → (∀ z, T z → U z) → (U v ↔ U e)) := by
  obtain ⟨v,sv,pv,y,ty,rfl⟩ := h
  refine ⟨v,sv,pv,?_⟩
  intro U u sub
  rw [← he]
  have uy := sub y ty
  refine ⟨fun uv => u.add uv uy, fun h' => ?_⟩
  have cancel : v + y + sm (-1) y = v := by
    ext <;> simp only [add_a,add_b,add_c,add_d,sm] <;> grind
  exact cancel ▸ u.add h' (u.scale (-1) uy)

theorem solve_a (s : Closed S) (t : Closed T) (start : S va)
    (b : ∃ v, (S v ∨ T v) ∧ v.a = 0 ∧ v.b = 1)
    (c : ∃ v, (S v ∨ T v) ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 1)
    (d : S ed ∨ T ed) :
    ∃ v, S v ∧ v.a = 1 ∧ (∀ U : Space, Closed U → (∀ x, T x → U x) → (U v ↔ U ea)) := by
  obtain ⟨z,hz,za,zb⟩ := b
  obtain ⟨w,hw,wa,wb,wc⟩ := c
  have h : Decomp S T (fun v => v.a = 1) va := seed t start rfl
  have h₁ := adjust s t h hz (-va.b) (by simp [sm,za,Rat.add_zero])
  let x := va + sm (-va.b) z
  have h₂ := adjust s t h₁ hw (-x.c) (by simp [sm,wa,Rat.add_zero])
  let y := x + sm (-x.c) w
  have h₃ := adjust s t h₂ d (-y.d) (by simp [sm,ed,Rat.add_zero])
  apply finish h₃
  ext <;> simp only [add_a,add_b,add_c,add_d,y,x,va,ea,ed,sm,za,zb,wa,wb,wc] <;> grind

theorem solve_b (s : Closed S) (t : Closed T) (start : S vb)
    (c : ∃ v, (S v ∨ T v) ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 1)
    (d : S ed ∨ T ed) :
    ∃ v, S v ∧ v.a = 0 ∧ v.b = 1 ∧
      (∀ U : Space, Closed U → (∀ x, T x → U x) → (U v ↔ U eb)) := by
  obtain ⟨w,hw,wa,wb,wc⟩ := c
  have h : Decomp S T (fun v => v.a = 0 ∧ v.b = 1) vb := seed t start ⟨rfl,rfl⟩
  have h₁ := adjust s t h hw (-vb.c) (by simp [sm,wa,wb,Rat.add_zero])
  let x := vb + sm (-vb.c) w
  have h₂ := adjust s t h₁ d (-x.d) (by simp [sm,ed,Rat.add_zero])
  obtain ⟨v,sv,⟨a,b⟩,u⟩ := finish (e := eb) h₂ (by
    ext <;> simp only [add_a,add_b,add_c,add_d,x,vb,eb,ed,sm,wa,wb,wc] <;> grind)
  exact ⟨v,sv,a,b,u⟩

theorem solve_c (s : Closed S) (t : Closed T) (start : S vc)
    (d : S ed ∨ T ed) :
    ∃ v, S v ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 1 ∧
      (∀ U : Space, Closed U → (∀ x, T x → U x) → (U v ↔ U ec)) := by
  have h : Decomp S T (fun v => v.a = 0 ∧ v.b = 0 ∧ v.c = 1) vc :=
    seed t start ⟨rfl,rfl,rfl⟩
  have h₁ := adjust s t h d (-vc.d) (by simp [sm,ed,Rat.add_zero])
  obtain ⟨v,sv,⟨a,b,c⟩,u⟩ := finish (e := ec) h₁ (by
    ext <;> simp only [add_a,add_b,add_c,add_d,vc,ec,ed,sm] <;> grind)
  exact ⟨v,sv,a,b,c,u⟩

end RA.Quad
