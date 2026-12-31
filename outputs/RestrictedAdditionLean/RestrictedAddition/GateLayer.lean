import RestrictedAddition.GateMask

namespace RA.Gate
open Tour (Mask Out le slot)

/-- Each output coordinate is a monotone Boolean formula in the six region memberships. -/
def layer : Mode → Mask → Out
  | ⟨false, false, false, false, false⟩, s =>
    ⟨(s.r) || (s.q && s.v) || (s.p && s.u && s.w) || (s.q && s.u && s.w) || (s.p && s.v && s.w),
     (s.q) || (s.p && s.u) || (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.u) || (s.w)⟩
  | ⟨false, false, false, false, true⟩, s =>
    ⟨(s.r) || (s.q && s.u) || (s.p && s.u && s.w) || (s.p && s.v && s.w) || (s.q && s.v && s.w),
     (s.p && s.u) || (s.v) || (s.p && s.w) || (s.q && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨false, false, false, true, false⟩, s =>
    ⟨(s.r) || (s.q && s.u) || (s.q && s.v) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p) || (s.q) || (s.u) || (s.v),
     (s.p && s.q) || (s.p && s.u) || (s.p && s.v) || (s.w)⟩
  | ⟨false, false, false, true, true⟩, s =>
    ⟨(s.r) || (s.q && s.u) || (s.q && s.v) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p) || (s.q) || (s.u) || (s.v),
     (s.p && s.q) || (s.p && s.u) || (s.p && s.v) || (s.w)⟩
  | ⟨false, false, true, false, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.w),
     (s.q && s.r) || (s.q && s.u) || (s.v) || (s.p && s.r && s.w) || (s.u && s.w),
     (s.p) || (s.u) || (s.w)⟩
  | ⟨false, false, true, false, true⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.p && s.w) || (s.q && s.w),
     (s.v) || (s.p && s.r && s.w) || (s.q && s.r && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨false, false, true, true, false⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.p && s.v) || (s.q && s.v),
     (s.p) || (s.q) || (s.u) || (s.v),
     (s.w)⟩
  | ⟨false, false, true, true, true⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.p && s.v) || (s.q && s.v),
     (s.p) || (s.q) || (s.u) || (s.v),
     (s.w)⟩
  | ⟨false, true, false, false, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.w),
     (s.q && s.u) || (s.p && s.r && s.u) || (s.v) || (s.u && s.w),
     (s.p) || (s.u) || (s.w)⟩
  | ⟨false, true, false, false, true⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.w),
     (s.p && s.q && s.u) || (s.p && s.r && s.u) || (s.v) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨false, true, false, true, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.w),
     (s.u) || (s.v),
     (s.p) || (s.w)⟩
  | ⟨false, true, false, true, true⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.w),
     (s.u) || (s.v),
     (s.p) || (s.w)⟩
  | ⟨false, true, true, false, false⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.v) || (s.u && s.w),
     (s.u) || (s.w)⟩
  | ⟨false, true, true, false, true⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.v) || (s.u && s.w),
     (s.u) || (s.w)⟩
  | ⟨false, true, true, true, false⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.u) || (s.v),
     (s.w)⟩
  | ⟨false, true, true, true, true⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.u) || (s.v),
     (s.w)⟩
  | ⟨true, false, false, false, false⟩, s =>
    ⟨(s.r) || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, false, false, false, true⟩, s =>
    ⟨(s.r) || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, false, false, true, false⟩, s =>
    ⟨(s.r) || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p) || (s.u) || (s.v),
     (s.q) || (s.p && s.u) || (s.p && s.v) || (s.w)⟩
  | ⟨true, false, false, true, true⟩, s =>
    ⟨(s.r) || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p) || (s.u) || (s.v),
     (s.q) || (s.p && s.u) || (s.p && s.v) || (s.w)⟩
  | ⟨true, false, true, false, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.w),
     (s.v) || (s.p && s.q && s.w) || (s.p && s.r && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, false, true, false, true⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.w),
     (s.v) || (s.p && s.q && s.w) || (s.p && s.r && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, false, true, true, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.v),
     (s.p) || (s.u) || (s.v),
     (s.w)⟩
  | ⟨true, false, true, true, true⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.v),
     (s.p) || (s.u) || (s.v),
     (s.w)⟩
  | ⟨true, true, false, false, false⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.p && s.w) || (s.q && s.w),
     (s.p && s.r && s.u) || (s.q && s.r && s.u) || (s.v) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, true, false, false, true⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.p && s.w) || (s.q && s.w),
     (s.p && s.r && s.u) || (s.q && s.r && s.u) || (s.v) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, true, false, true, false⟩, s =>
    ⟨(s.r) || (s.p && s.w) || (s.q && s.w),
     (s.u) || (s.v),
     (s.p) || (s.q) || (s.w)⟩
  | ⟨true, true, false, true, true⟩, s =>
    ⟨(s.r) || (s.p && s.w) || (s.q && s.w),
     (s.u) || (s.v),
     (s.p) || (s.q) || (s.w)⟩
  | ⟨true, true, true, false, false⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.v) || (s.u && s.w),
     (s.u) || (s.w)⟩
  | ⟨true, true, true, false, true⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.v) || (s.u && s.w),
     (s.u) || (s.w)⟩
  | ⟨true, true, true, true, false⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.u) || (s.v),
     (s.w)⟩
  | ⟨true, true, true, true, true⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.u) || (s.v),
     (s.w)⟩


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
  obtain ⟨a,b,c,d,e⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [layer,Bool.and_eq_true,Bool.or_eq_true] <;> unfold le at h <;> grind

end RA.Gate
