import RestrictedAddition.TailSplit

namespace RA.Tail
open Pair Gate Grouped
variable {es l k v : History} {L : List Nat} {a b c d x : Nat} {P F G : Pred}

theorem aim (ab : Loose es L a b) (hx : x ∈ L) (px : P x)
    (ext : ∀ i ∈ L, Ext L es P i → F i)
    (send : Cargo es L a (Parents l a) (Knows es x)) :
    Cargo es L a (Parents l a) (fun i => P i ∨ F i) := by
  intro p hp sel u r cut i hi ip
  by_cases h : P i
  · exact .inl h
  · have ix : i ≠ x := fun e => h (e.symm ▸ px)
    exact .inr (ext i hi ⟨h,x,hx,px,ab.hc i x hx ix (send p hp sel u r cut i hi ip)⟩)

theorem to_early (ab : Loose es L a b) (r : Contact es L a b l)
    (ban : Miss es L b a k)
    (bb : Two es L b c F (Gate.Early es L b k) (Late es L b k)) :
    Slice es L a b l (fun i => Gate.Early es L b k i ∨ (path i b es ∧ F i)) := by
  refine ⟨r.pre,r.ban,?_⟩
  rcases r.via with empty|⟨y,hy,z,ay,cargo⟩
  · exact fun p hp sel => (empty p hp sel).elim
  · have py := (cover z k).resolve_right (fun q => ban y hy q ay)
    exact aim ab hy py bb.ep cargo

theorem one (ab : Loose es L a b) : One es L a (Zone es L a) :=
  ⟨fun _ hi e => ⟨area_parents hi trivial e,pathOfEdge e⟩,
    fun _ hi ext => crosses ab hi ext,area_nosend_loose ab _⟩

theorem to_zone (ab : Loose es L a b) (r : Contact es L a b l)
    (bb : One es L b (Zone es L b)) :
    Slice es L a b l (fun i => Zone es L b i ∨ path i b es) := by
  refine ⟨r.pre,r.ban,?_⟩
  rcases r.via with empty|⟨y,hy,z,_,cargo⟩
  · exact fun p hp sel => (empty p hp sel).elim
  · exact aim ab hy z bb.ep cargo

theorem highDB (db : Loose es L d b) (r : HighContact es L b c d k v)
    (bb : Two es L b c F (Gate.Early es L b k) (Late es L b k)) :
    Slice es L d b v (fun i => Late es L b k i ∨ path i b es) := by
  obtain ⟨y,hy,z,_,cargo⟩ := r.via
  exact ⟨r.pre,r.ban,aim db hy z bb.eq cargo⟩

theorem bowTarget (bd : Loose es L b d) (r : Contact es L b d l) (ban : Miss es L d b k)
    (dd : Three es L d c a true (fun i => Zone es L c i ∨ path i c es) (Knows es a)
      (Start es L d v k) (Between es L d v k) (Late es L d k)) :
    ∃ z, Slice es L b d l (BowDest es a c d z (Zone es L c)
      (Start es L d v k) (Between es L d v k)) := by
  rcases r.via with empty|⟨y,hy,q,by',cargo⟩
  · exact ⟨true,r.pre,r.ban,fun p hp sel => (empty p hp sel).elim⟩
  · have py := (cover q k).resolve_right (fun h => ban y hy h by')
    rcases earlier py v with left|right
    · exact ⟨true,r.pre,r.ban,aim bd hy left dd.ep cargo⟩
    · exact ⟨false,r.pre,r.ban,aim bd hy right dd.eq cargo⟩

theorem lowTarget (cd : Loose es L c d) (r : Contact es L c d l) (ban : Miss es L d c k)
    (dd : Two es L d a (Knows es a) (Gate.Early es L d k) (Late es L d k)) (v : History) :
    Slice es L c d l (fun i => Start es L d v k i ∨ Between es L d v k i ∨
       (path i d es ∧ path i a es)) := by
  refine ⟨r.pre,r.ban,?_⟩
  intro p hp sel u s cut i hi ip
  rcases (to_early cd r ban dd).pass p hp sel u s cut i hi ip with e|data
  · exact (earlier e v).elim Or.inl (fun x => .inr (.inl x))
  · exact .inr (.inr data)

theorem highBans (ban : Miss es L d c k) (first : Miss es L d c v) :
    NoSend L es c (fun i => Between es L d v k i ∨ Late es L d k i) := by
  rintro i hi (e|e)
  · exact first i hi (area_mono (I:=fun p => (p,d) ∉ v ∧ (p,d) ∈ k) (fun _ h => h.1) e)
  · exact ban i hi e

theorem highTarget (cd : Loose es L c d) (r : Contact es L c d l) (ban : Miss es L d c k)
    (first : Miss es L d c v)
    (dd : Three es L d b a true F (Knows es a)
      (Start es L d v k) (Between es L d v k) (Late es L d k)) :
    Slice es L c d l (fun i => Start es L d v k i ∨
      (path i d es ∧ F i ∧ path i a es)) := by
  refine ⟨r.pre,r.ban,?_⟩
  rcases r.via with empty|⟨y,hy,q,cy,cargo⟩
  · exact fun p hp sel => (empty p hp sel).elim
  · have py := (cover q k).resolve_right (fun h => ban y hy h cy)
    have sy := (earlier py v).resolve_right (fun h => highBans ban first y hy (.inl h) cy)
    exact aim cd hy sy dd.ep cargo

end RA.Tail
