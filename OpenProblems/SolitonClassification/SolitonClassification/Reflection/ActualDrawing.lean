import SolitonClassification.Reflection.ClocksTogether

/-! # Every original profile has unit speed in scaled arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

def track (q : Profile) (τ : ℝ) := drawing q (q.A*τ)

theorem tangent (q : Profile) (τ : ℝ) :
    HasDerivAt (track q)
      ((q.c.tx (q.A*τ):ℂ)+(q.c.ty (q.A*τ):ℂ)*Complex.I) τ := by
  have p : (q.A:ℂ)≠0 := Complex.ofReal_ne_zero.mpr q.Ap.ne'
  have v := (hasDerivAt_id' τ).const_mul q.A
  apply ((((q.c.dx (q.A*τ)).ofReal_comp.add
    ((q.c.dy (q.A*τ)).ofReal_comp.mul_const Complex.I)).scomp τ v).div_const (q.A:ℂ)).congr_deriv
  rw [mul_one,Complex.real_smul]
  field_simp

theorem unit (q : Profile) (τ : ℝ) : ‖deriv (track q) τ‖=1 := by
  rw [(tangent q τ).deriv]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simpa [sq] using q.c.unit (q.A*τ)

theorem track_lip (q : Profile) (x y : ℝ) : dist (track q x) (track q y)≤|x-y| :=
  unit_speed (g:=deriv (track q))
    (fun t => (tangent q t).differentiableAt.hasDerivAt) (unit q) x y

theorem resample (q : Profile) (p : Journey) (a x : ℝ) :
    dist (scene p q x) (track q (time a x))≤|time a x-p.clock x/q.A| := by
  have w := track_lip q (time a x) (p.clock x/q.A)
  rw [show track q (p.clock x/q.A)=scene p q x by
    rw [track,mul_div_cancel₀ _ q.Ap.ne'];rfl,dist_comm] at w
  exact w

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.unit
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.resample
