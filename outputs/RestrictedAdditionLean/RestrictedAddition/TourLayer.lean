import RestrictedAddition.TourDefs

namespace RA.Tour

/-- Each output coordinate is a monotone Boolean formula in the six region memberships. -/
def layer : Mode → Mask → Out
  | ⟨false, false, false, false⟩, s =>
    ⟨(s.r) || (s.q && s.u) || (s.q && s.v) || (s.p && s.u && s.v) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.q) || (s.p && s.u) || (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.u) || (s.w)⟩
  | ⟨false, false, false, true⟩, s =>
    ⟨(s.r) || (s.q && s.u) || (s.q && s.v) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.q) || (s.u) || (s.v) || (s.p && s.w),
     (s.p) || (s.w)⟩
  | ⟨false, false, true, false⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.q && s.v) || (s.p && s.v && s.w),
     (s.q) || (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.u) || (s.w)⟩
  | ⟨false, false, true, true⟩, s =>
    ⟨(s.r) || (s.p && s.u) || (s.q && s.u) || (s.p && s.v) || (s.q && s.v),
     (s.p) || (s.q) || (s.u) || (s.v),
     (s.w)⟩
  | ⟨false, true, false, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u && s.v) || (s.p && s.w),
     (s.p && s.u) || (s.q && s.u) || (s.v) || (s.u && s.w),
     (s.p) || (s.u) || (s.w)⟩
  | ⟨false, true, false, true⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.w),
     (s.u) || (s.v),
     (s.p) || (s.w)⟩
  | ⟨false, true, true, false⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.q && s.u) || (s.v) || (s.u && s.w),
     (s.u) || (s.w)⟩
  | ⟨false, true, true, true⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.u) || (s.v),
     (s.w)⟩
  | ⟨true, false, false, false⟩, s =>
    ⟨(s.r) || (s.p && s.q && s.v) || (s.p && s.u && s.v) || (s.q && s.u && s.v) || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p && s.q) || (s.p && s.u) || (s.q && s.u) || (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, false, false, true⟩, s =>
    ⟨(s.r) || (s.q && s.w) || (s.p && s.u && s.w) || (s.p && s.v && s.w),
     (s.p && s.q) || (s.u) || (s.v) || (s.p && s.w),
     (s.p) || (s.q) || (s.w)⟩
  | ⟨true, false, true, false⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.v && s.w),
     (s.v) || (s.p && s.w) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, false, true, true⟩, s =>
    ⟨(s.q) || (s.r) || (s.p && s.u) || (s.p && s.v),
     (s.p) || (s.u) || (s.v),
     (s.w)⟩
  | ⟨true, true, false, false⟩, s =>
    ⟨(s.r) || (s.p && s.u && s.v) || (s.q && s.u && s.v) || (s.p && s.w) || (s.q && s.w),
     (s.p && s.u) || (s.q && s.u) || (s.v) || (s.u && s.w),
     (s.p) || (s.q) || (s.u) || (s.w)⟩
  | ⟨true, true, false, true⟩, s =>
    ⟨(s.r) || (s.p && s.w) || (s.q && s.w),
     (s.u) || (s.v),
     (s.p) || (s.q) || (s.w)⟩
  | ⟨true, true, true, false⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.v) || (s.u && s.w),
     (s.u) || (s.w)⟩
  | ⟨true, true, true, true⟩, s =>
    ⟨(s.p) || (s.q) || (s.r),
     (s.u) || (s.v),
     (s.w)⟩

end RA.Tour
