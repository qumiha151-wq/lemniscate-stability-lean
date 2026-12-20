import SolitonClassification.Mirror.ThreePrimitive

/-! # Choosing a positive-curvature origin in normalized arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def slowAt (p : Profile) (s : ℝ) := (s-p.o)/p.A

theorem recovered_time (p : Profile) (s : ℝ) : p.arcAt (slowAt p s)=s := by
  rw [Profile.arcAt,slowAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel]

structure Origin (p : Profile) (x : ℝ) : Prop where
  mirror : MirrorPoint p.X (p.arcAt x)
  crest : 0<p.c.k (p.arcAt x)

namespace Origin
variable {p : Profile} {x : ℝ} (o : Origin p x)
include o

theorem pure : p.b=0 ∧ p.a=1 := pure_at o.mirror.even
theorem normal : NormalMark p (p.arcAt x) := normal_mark o.mirror.even

theorem vertical : p.slow.v x=0 := by
  change p.c.v (p.arcAt x)/p.A^2/p.slow.w x=0
  rw [o.normal.1,zero_div,zero_div]

omit o in
theorem stress : p.slow.w x=relativeStress p (p.arcAt x) := by
  rw [p.slow_size,p.A_sq];rfl

theorem live : 0<p.slow.w x := by
  rw [stress,relativeStress,Radius.stress]
  have k := o.crest
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) p.Hp

theorem maximum : p.slow.m x=1 := by
  have i : 0<p.slow.m x := div_pos (div_pos o.crest p.Ap) (p.slow.r_pos o.live)
  have v := p.slow.angle_sum o.live
  rw [o.vertical,zero_pow (by decide : (2:ℕ)≠0),add_zero,Motion.cosine] at v
  have e : p.slow.m x^2=1 := (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp (by rw [v,one_pow])
  exact (sq_eq_sq₀ i.le zero_le_one).mp (by rw [e,one_pow])

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.maximum
