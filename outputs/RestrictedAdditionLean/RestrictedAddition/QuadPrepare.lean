import RestrictedAddition.QuadFrame
import RestrictedAddition.QuadOrder
import RestrictedAddition.QuadSolve

namespace RA.Quad.Frame
open Pair Grouped Gate

variable (f : Frame)

def feeds (r p i : Nat) : Prop :=
  i = p ∨ Ext f.L f.es (Root f.es f.L r p) i

def localSpace (r p : Nat) : Space :=
  fun v => ∀ i ∈ f.L, Root f.es f.L r p i → f.allowed i v

abbrev Later := Nat → Space → Prop

def paid (r p : Nat) (later : Later) : Space :=
  fun v => ∀ i ∈ f.L, f.feeds r p i → ∀ T : Space, f.covers i T → later i T → T v

theorem lc (r p : Nat) : Closed (f.localSpace r p) := by
  have h (i) : Closed (f.allowed i) := hull_closed _
  exact ⟨fun i _ _ => (h i).zero, fun x y i hi z => (h i).add (x i hi z) (y i hi z),
    fun q {_} x i hi z => (h i).scale q (x i hi z)⟩

theorem payc (r p : Nat) (later : Later) : Closed (f.paid r p later) :=
  ⟨fun _ _ _ _ h _ => h.1.zero,
    fun x y i hi z T h l => h.1.add (x i hi z T h l) (y i hi z T h l),
    fun q {_} x i hi z T h l => h.1.scale q (x i hi z T h l)⟩

/-- A vector usable on an entire cone. With the later coordinates
available, it is interchangeable with the unit at the target. -/
structure Ticket (r p : Nat) (later : Later) (e v : Vec) : Prop where
  mark : ∀ i, Root f.es f.L r p i → f.W i v
  code : ∀ i ∈ f.L, f.feeds r p i → ∀ T : Space, f.covers i T → later i T → (T v ↔ T e)

def Route (r : Nat) (later : Later) (e : Vec) (shape : Space) : Prop :=
  ∀ p ∈ f.L, (p,r) ∈ f.es → ∃ v, shape v ∧ f.Ticket r p later e v

variable {f} {r p s u : Nat} {later next : Later} {e v : Vec} {shape : Space}

theorem make (base : Loose f.es f.L r s)
    (right : ∀ i T, f.known i T → later i T)
    (unit : ∀ i T, f.known i T → path i r f.es → T e)
    (fit : f.localSpace r p v)
    (rel : ∀ U : Space, Closed U → (∀ x, f.paid r p later x → U x) → (U v ↔ U e)) :
    f.Ticket r p later e v := by
  have code (i : Nat) (hi : i ∈ f.L) (z : f.feeds r p i) (T : Space)
      (w : f.covers i T) (l : later i T) : T v ↔ T e :=
    rel T w.1 (fun _ a => a i hi z T w l)
  refine ⟨f.offer fit ?_,code⟩
  intro i hi ext T w k
  exact (code i hi (.inr ext) T w (right i T k)).mpr (unit i T k (crosses base hi ext))

theorem Route.recover (rte : f.Route r later e shape)
    {i : Nat} (hi : i ∈ f.L) (T : Space) (w : f.covers i T) (l : later i T)
    (hiddenPay : hidden f.es i r → T e) (path' : path i r f.es) : T e := by
  by_cases m : (i,r) ∈ f.es
  · obtain ⟨y,_,z⟩ := rte i hi m
    exact (z.code i hi (.inl rfl) T w l).mp (w.2 y (z.mark i (area_parents hi rfl m)))
  exact hiddenPay ⟨path',m⟩

theorem feed_cargo {I F : Pred} (base : Loose f.es f.L r s) (hp : p ∈ f.L)
    (pe : (p,r) ∈ f.es) (sel : I p) (cargo : Cargo f.es f.L r I F)
    {i : Nat} (hi : i ∈ f.L) (feed : f.feeds r p i) : F i := by
  rcases feed with rfl | ext
  · obtain ⟨l,u,eq⟩ := List.append_of_mem pe
    exact cargo _ hp sel l u eq _ hi (pathRefl _ _)
  · obtain ⟨l,u,q,eq,hq,qp,iq⟩ := area_ext_loose base hi ext
    change q = p at qp
    subst q
    exact cargo p hq sel l u eq i hi (pathOfEdge iq)

/-- The cut supplies either an allowed vector (a late root), or a vector
paid for by the later coordinates. In the latter case the vector can
come from a different cone when the two vertices have no direct edge. -/
theorem transfer (base : Loose f.es f.L r s) (points : Points f.es f.L r s)
    (no : ¬path s r f.es) (hp : p ∈ f.L) (pe : (p,r) ∈ f.es)
    (rte : f.Route s next e shape)
    (unit : ∀ i T, later i T → path i s f.es → T e)
    (tail : ∀ i T, later i T → next i T)
    (av : ∀ i, (s,i) ∉ f.es → f.allowed i v)
    (vs : shape v) (es' : shape e) :
    ∃ y, (f.localSpace r p y ∨ f.paid r p later y) ∧ shape y := by
  obtain ⟨l,z⟩ := points
  by_cases sel : Parents l r p
  · rcases z.pass with h | ⟨x,hx,⟨u,q,j,eq,hj,_,back⟩,h⟩
    · exact ⟨e,.inr fun i hi a T _ t => unit i T t (feed_cargo base hp pe sel h hi a),es'⟩
    have je : (j,s) ∈ f.es := by rw [eq]; simp
    have zx : Root f.es f.L s j x := ⟨u,q,j,eq,hj,rfl,back⟩
    obtain ⟨y,shape',b⟩ := rte j hj je
    refine ⟨y,.inr ?_,shape'⟩
    intro i hi a T w t
    rcases enter base.hc hx zx (feed_cargo base hp pe sel h hi a) with mem | ext
    · exact w.2 y (b.mark i mem)
    · have sr : Loose f.es f.L s r :=
        ⟨base.hi,base.hf,(List.Perm.swap s r f.L).nodup base.nd,base.ho,base.hc⟩
      exact (b.code i hi (.inr ext) T w (tail i T t)).mpr (unit i T t (crosses sr hi ext))
  · refine ⟨v,.inl ?_,vs⟩
    intro i hi z'
    exact av i (z.late no i hi (area_mono (fun j eq => by subst j; exact sel) z'))

end RA.Quad.Frame
