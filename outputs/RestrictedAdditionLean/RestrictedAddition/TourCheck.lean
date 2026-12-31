import RestrictedAddition.TourLayer

namespace RA.Tour

def slot (x y k : Bool) : Int :=
  min (x.toNat : Int) ((k.toNat : Int) - (y && !x).toNat)

def safe (m : Mode) (s : Mask) (k : Out) : Prop :=
  let a := layer m s
  let b := layer m (more m s k)
  ((pa m s k).toNat : Int) + (pb s k).toNat + (pc s k).toNat ≤
    slot a.x b.x k.x + slot a.y b.y k.y + slot a.z b.z k.z

def enough (m : Mode) (s : Mask) : Prop :=
  let a := layer m s
  let f := free m s
  a.x.toNat + a.y.toNat + a.z.toNat ≤ f ∧
    (a.x && decide (capA m < 2)).toNat + (a.y && decide (capB m < 2)).toNat ≤ f-1 ∧
    (a.x && decide (capA m < 1)).toNat ≤ f-2

instance (m : Mode) (s : Mask) (k : Out) : Decidable (safe m s k) := by unfold safe; exact inferInstance
instance (m : Mode) (s : Mask) : Decidable (enough m s) := by unfold enough; exact inferInstance

theorem monotone {m : Mode} {s t : Mask} (h : le s t) :
    ((layer m s).x → (layer m t).x) ∧ ((layer m s).y → (layer m t).y) ∧
      ((layer m s).z → (layer m t).z) := by
  obtain ⟨a,b,c,d⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [layer,Bool.and_eq_true,Bool.or_eq_true] <;> unfold le at h <;> grind

end RA.Tour
