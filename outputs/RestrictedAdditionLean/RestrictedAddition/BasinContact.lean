import RestrictedAddition.BasinRegions

namespace RA.Basin
open Gate Pair Grouped

variable {es l s k : History} {L : List Nat} {u a b c d v x : Nat}
    {f h : Bool} {db : Target} {F P Q R U W X Y : Pred}

/-- A contact with one cone pays for all labels carried across its
cut. Each such label either belongs to the cone or enters its boundary. -/
private theorem transfer {Z G : Pred} (hc : CleanRows es L) (hf : fresh es)
    (cut : es = l ++ (v,x)::s) (hx : x ∈ L) (zx : Z x)
    (ext : ∀ i ∈ L, Ext L es Z i → G i) :
    Cargo es L v (Parents l v) (fun i => Z i ∨ G i) := by
  intro p hp sel r t eq i hi ip
  have reach := cut_cargo hf cut p hp sel r t eq i hi ip
  by_cases mem : Z i
  · exact .inl mem
  have ix : i ≠ x := fun e => mem (e.symm ▸ zx)
  exact .inr (ext i hi ⟨mem,x,hx,zx,hc i x hx ix reach⟩)

/-- Pick a target according to a witness root. The same ordinary
vertex may lie in several cones, so we retain the side of the cut. -/
private theorem land {z : Bool} {b' : Nat}
    (hc : CleanRows es L) (hf : fresh es)
    (tri : Trio es L u a b' f F P Q R)
    (cut : es = l ++ (v,x)::s) (hx : x ∈ L)
    (dest : (z = true ∧ (P x ∨ (f = true ∧ Q x))) ∨
      (z = false ∧ ((f = false ∧ Q x) ∨ R x))) :
    ∃ j, early f j = z ∧ Cargo es L v (Parents l v) (Arrive es u a f j F P Q R) := by
  rcases dest with ⟨rfl,px|⟨ff,qx⟩⟩|⟨rfl,⟨ff,qx⟩|rx⟩
  · exact ⟨.first,by simp [early],transfer hc hf cut hx px tri.ep⟩
  · exact ⟨.middle,by simp [early,ff],transfer hc hf cut hx qx tri.eq⟩
  · exact ⟨.middle,by simp [early,ff],transfer hc hf cut hx qx tri.eq⟩
  · exact ⟨.last,by simp [early],transfer hc hf cut hx rx tri.er⟩

private theorem cover (es : History) (L : List Nat) (u : Nat) (k : History)
    {i : Nat} (zone : Zone es L u i) :
    Gate.Early es L u k i ∨ Late es L u k i := by
  obtain ⟨r,t,p,e,hp,_,back⟩ := zone
  by_cases sel : (p,u) ∈ k
  · exact .inl ⟨r,t,p,e,hp,sel,back⟩
  · exact .inr ⟨r,t,p,e,hp,sel,back⟩

/-- Either D misses every B cone after B → C, or the contact with
one of those cones supplies the stronger C exclusion at D. -/
theorem contact_b (bd : Loose es L b d) (dc : Loose es L d c)
    (cut : es = l ++ (b,c)::s)
    (bn : ¬path b d es) (cn : ¬path c d es) (dn : ¬path d b es)
    (rev : ¬Points es L b d) (tri : Trio es L b a c f (Knows es c) Q R U)
    (left : ∀ i ∈ L, Gate.Early es L b l i → Q i ∨ (f = true ∧ R i))
    (right : ∀ i ∈ L, Late es L b l i ↔ (f = false ∧ R i) ∨ U i) :
    ∃ db k, List.IsPrefix k es ∧ Miss es L d b k ∧
      Cargo es L d (Parents k d) (ToB es a b c f db Q R U) ∧
      (early f db = true → NoSend L es d (fun i => (f = false ∧ R i) ∨ U i)) ∧
      (early f db = false → Miss es L d c k) := by
  have dB : Loose es L d b :=
    ⟨bd.hi,bd.hf,(List.Perm.swap d b L).nodup bd.nd,bd.ho,bd.hc⟩
  have db0 : (d,b) ∉ es := fun e => dn (pathOfEdge e)
  have bd0 : (b,d) ∉ es := fun e => bn (pathOfEdge e)
  rcases Apex.reverse_cut bd dc cut db0 bn cn dn rev with no | ⟨k,r,x,eq,hx,tx,mb,mc⟩
  · obtain ⟨k,r,x,eq,hx,z,mb⟩ := Apex.forced_contact dB db0 bd0 bn rev
    have dx : (d,x) ∈ es := by rw [eq]; simp
    have sx := (cover es L b l z).resolve_right (fun tx => no x hx tx dx)
    obtain ⟨j,jt,send⟩ := land bd.hc bd.hf tri eq hx (z:=true) (.inl ⟨rfl,left x hx sx⟩)
    exact ⟨j,k,⟨_,eq.symm⟩,mb,send,fun _ i hi t => no i hi ((right i hi).mpr t),
      fun e => (Bool.noConfusion (jt.symm.trans e))⟩
  · obtain ⟨j,jf,send⟩ := land bd.hc bd.hf tri eq hx (z:=false)
      (.inr ⟨rfl,(right x hx).mp tx⟩)
    exact ⟨j,k,⟨_,eq.symm⟩,mb,send,fun e => (Bool.noConfusion (jf.symm.trans e)),fun _ => mc⟩

/-- A late D → B target forces an early C → D target. -/
theorem contact_d (cd : Loose es L c d) (dn : ¬path d c es) (cn : ¬path c d es)
    (rev : ¬Points es L d c) (tri : Trio es L d a b h (ToB es a b c f db Q R U) W X Y)
    (left : ∀ i ∈ L, Gate.Early es L d k i → W i ∨ (h = true ∧ X i))
    (right : ∀ i ∈ L, Late es L d k i ↔ (h = false ∧ X i) ∨ Y i)
    (mc : early f db = false → Miss es L d c k) :
    ∃ j l, List.IsPrefix l es ∧ Miss es L c d l ∧
      Cargo es L c (Parents l c) (ToD es a b c d f h j db Q R U W X Y) ∧
      (early f db = false → early h j = true) := by
  obtain ⟨l,r,x,eq,hx,z,md⟩ := Apex.forced_contact cd (fun e => cn (pathOfEdge e))
    (fun e => dn (pathOfEdge e)) dn rev
  rcases cover es L d k z with sx|tx
  · obtain ⟨j,jt,send⟩ := land cd.hc cd.hf tri eq hx (z:=true) (.inl ⟨rfl,left x hx sx⟩)
    exact ⟨j,l,⟨_,eq.symm⟩,md,send,fun _ => jt⟩
  · obtain ⟨j,_,send⟩ := land cd.hc cd.hf tri eq hx (z:=false) (.inr ⟨rfl,(right x hx).mp tx⟩)
    exact ⟨j,l,⟨_,eq.symm⟩,md,send,fun e => (mc e x hx tx (by rw [eq]; simp)).elim⟩

end RA.Basin
