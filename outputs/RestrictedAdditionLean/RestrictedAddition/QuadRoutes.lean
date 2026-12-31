import RestrictedAddition.QuadPrepare
import RestrictedAddition.QuadBudget

namespace RA.Quad
open Gate Grouped Pair

namespace Frame
variable (f : Frame)

abbrev rows := [f.a,f.b,f.c,f.d]
def one (i : Nat) (T : Space) := path i f.d f.es → T ed
def two (i : Nat) (T : Space) := (path i f.c f.es → T ec) ∧ f.one i T
def three (i : Nat) (T : Space) := (path i f.b f.es → T eb) ∧ f.two i T

def D := f.Route f.d (fun _ _ => True) ed (fun v => v = ed)
def C := f.Route f.c f.one ec (fun v => v.a=0 ∧ v.b=0 ∧ v.c=1)
def B := f.Route f.b f.two eb (fun v => v.a=0 ∧ v.b=1)
def A := f.Route f.a f.three ea (fun v => v.a=1)

variable {f} {t : Nat}

theorem allowA (i) (h : (f.a,i) ∉ f.es) : f.allowed i va :=
  hull_mem (.inl ⟨h,rfl⟩)
theorem allowB (i) (h : (f.b,i) ∉ f.es) : f.allowed i vb :=
  hull_mem (.inr (.inl ⟨h,rfl⟩))
theorem allowC (i) (h : (f.c,i) ∉ f.es) : f.allowed i vc :=
  hull_mem (.inr (.inr (.inl ⟨h,rfl⟩)))
theorem allowD (i) (h : (f.d,i) ∉ f.es) : f.allowed i ed :=
  hull_mem (.inr (.inr (.inr ⟨h,rfl⟩)))

theorem loose {x y : Nat} (w : Setup f.es f.L f.rows t)
    (hx : x ∈ f.rows) (hy : y ∈ f.rows) (ne : x ≠ y) : Loose f.es f.L x y := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp w.nd
  have nx : x ∉ f.L := fun h => sep x hx x h rfl
  have ny : y ∉ f.L := fun h => sep y hy y h rfl
  exact ⟨fun _ h => (w.hi _ h).2.2,w.hf,by simp [ne,nx,ny,nd],w.ho,w.hc⟩

theorem avoid {x y : Nat} (cl : Clear f.es f.rows)
    (hx : x ∈ f.rows) (hy : y ∈ f.rows) (ne : x ≠ y)
    (p : Points f.es f.L x y) : ¬path y x f.es :=
  fun h => p.choose_spec.rev (cl y hy x hx ne.symm h)

theorem routeD (base : Loose f.es f.L f.d f.c) : f.D := by
  intro p _ _
  refine ⟨ed,rfl,make base (fun _ _ _ => trivial) (fun _ _ k => k.2.2.2) ?_ ?_⟩
  · exact fun i il z => allowD _ (area_nosend_loose base _ i il z)
  · exact fun _ _ _ => Iff.rfl

theorem stepD {x p : Nat} {l : Later} (base : Loose f.es f.L x f.d)
    (pts : Points f.es f.L x f.d) (no : ¬path f.d x f.es)
    (hp : p ∈ f.L) (pe : (p,x) ∈ f.es) (r : f.D)
    (right : ∀ i T, l i T → f.one i T) :
    f.localSpace x p ed ∨ f.paid x p l ed := by
  obtain ⟨v,h,rfl⟩ := transfer (later:=l) base pts no hp pe r right
    (fun _ _ _ => trivial) (allowD (f:=f)) rfl rfl
  exact h

theorem routeC (cd : Loose f.es f.L f.c f.d) (o : Points f.es f.L f.c f.d)
    (no : ¬path f.d f.c f.es) (d : f.D) : f.C := by
  intro p hp pe
  have side := stepD (l:=f.one) cd o no hp pe d (fun _ _ h => h)
  obtain ⟨v,fit,a,b,c,rel⟩ := solve_c (f.lc _ _) (f.payc _ _ _)
    (fun i h z => allowC _ (area_nosend_loose cd _ i h z)) side
  exact ⟨v,⟨a,b,c⟩,make cd (fun _ _ k => k.2.2.2) (fun _ _ k => k.2.2.1) fit rel⟩

theorem routeB (bc : Loose f.es f.L f.b f.c) (bd : Loose f.es f.L f.b f.d)
    (u : Points f.es f.L f.b f.c) (v : Points f.es f.L f.b f.d)
    (nc : ¬path f.c f.b f.es) (nd : ¬path f.d f.b f.es)
    (c : f.C) (d : f.D) : f.B := by
  intro p hp pe
  have sc := transfer (later:=f.two) bc u nc hp pe c
    (fun _ _ h => h.1) (fun _ _ h => h.2) (allowC (f:=f))
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  have sd := stepD (l:=f.two) bd v nd hp pe d (fun _ _ h => h.2)
  obtain ⟨y,fit,h1,h2,rel⟩ := solve_b (f.lc _ _) (f.payc _ _ _)
    (fun i h z => allowB _ (area_nosend_loose bc _ i h z)) sc sd
  exact ⟨y,⟨h1,h2⟩,make bc (fun _ _ k => k.2.2) (fun _ _ k => k.2.1) fit rel⟩

theorem routeA (ab : Loose f.es f.L f.a f.b) (ac : Loose f.es f.L f.a f.c)
    (ad : Loose f.es f.L f.a f.d) (o : Ordered f.es f.L f.a f.b f.c f.d)
    (nb : ¬path f.b f.a f.es) (nc : ¬path f.c f.a f.es) (nd : ¬path f.d f.a f.es)
    (b : f.B) (c : f.C) (d : f.D) : f.A := by
  intro p hp pe
  have sb := transfer (later:=f.three) ab o.ab nb hp pe b
    (fun _ _ h => h.1) (fun _ _ h => h.2) (allowB (f:=f)) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have sc := transfer (later:=f.three) ac o.ac nc hp pe c
    (fun _ _ h => h.2.1) (fun _ _ h => h.2.2) (allowC (f:=f))
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  have sd := stepD (l:=f.three) ad o.ad nd hp pe d (fun _ _ h => h.2.2)
  obtain ⟨v,fit,h,rel⟩ := solve_a (f.lc _ _) (f.payc _ _ _)
    (fun i h z => allowA _ (area_nosend_loose ab _ i h z)) sb sc sd
  exact ⟨v,h,make ab (fun _ _ k => k.2) (fun _ _ k => k.1) fit rel⟩

theorem via_routes (w : Setup f.es f.L f.rows t)
    (o : Ordered f.es f.L f.a f.b f.c f.d) (cl : Clear f.es f.rows) :
    deg f.es f.a + deg f.es f.b + deg f.es f.c + deg f.es f.d ≤
      (f.L.map (room f.es f.rows t)).sum + 6 := by
  have nd := (List.nodup_append.mp w.nd).1
  simp [rows] at nd
  have ha : f.a ∈ f.rows := by simp [rows]
  have hb : f.b ∈ f.rows := by simp [rows]
  have hc : f.c ∈ f.rows := by simp [rows]
  have hd : f.d ∈ f.rows := by simp [rows]
  have d := routeD (loose w hd hc (Ne.symm nd.2.2))
  have c := routeC (loose w hc hd nd.2.2) o.cd (avoid cl hc hd nd.2.2 o.cd) d
  have b := routeB (loose w hb hc nd.2.1.1) (loose w hb hd nd.2.1.2)
    o.bc o.bd (avoid cl hb hc nd.2.1.1 o.bc) (avoid cl hb hd nd.2.1.2 o.bd) c d
  have a := routeA (loose w ha hb nd.1.1) (loose w ha hc nd.1.2.1)
    (loose w ha hd nd.1.2.2) o (avoid cl ha hb nd.1.1 o.ab)
    (avoid cl ha hc nd.1.2.1 o.ac) (avoid cl ha hd nd.1.2.2 o.ad) b c d
  apply f.budget w (o.caps w)
  intro i hi T ht xa xb xc xd
  have u : f.one i T := Route.recover d hi T ht trivial xd
  have v : f.two i T := ⟨Route.recover c hi T ht u xc,u⟩
  have y : f.three i T := ⟨Route.recover b hi T ht v xb,v⟩
  exact ⟨Route.recover a hi T ht y xa,y⟩

end Frame
end RA.Quad
