import SolitonClassification.Reflection.EllipseImage

/-! # The sharp range of distances to the centre -/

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

namespace Oval

theorem ellipse_c (a : ℝ) : Continuous (ellipse a) := by unfold ellipse;fun_prop

theorem radial_sq (a ξ : ℝ) :
    ‖ellipse a ξ‖^2=D^2*(sin ξ^2+a^2*cos ξ^2) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,ellipse]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem radial {a : ℝ} (i : a∈Ioo (0:ℝ) 1) (ξ : ℝ) :
    ‖ellipse a ξ‖∈Icc (D*a) D := by
  have h := D_pos
  have p := i.1
  have r := pow_lt_one₀ p.le i.2 (show (2:ℕ)≠0 by decide)
  have k := sin_sq_add_cos_sq ξ
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [radial_sq,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    nlinarith [mul_nonneg (sub_nonneg.mpr r.le) (sq_nonneg (sin ξ)),congrArg (a^2*·) k]
  apply (sq_le_sq₀ (norm_nonneg _) h.le).mp
  rw [radial_sq]
  apply mul_le_of_le_one_right (sq_nonneg D)
  nlinarith [mul_nonneg (sub_nonneg.mpr r.le) (sq_nonneg (cos ξ))]

def trace (a s : ℝ) := ellipse a (anomaly a (quarterMass a*s))

theorem trace_c {a : ℝ} (b : 0<a) : Continuous (trace a) :=
  (ellipse_c _).comp ((continuous_iff_continuousAt.2 fun x =>
    (anomaly_d b x).continuousAt).comp (continuous_const.mul continuous_id))

theorem trace_zero {a : ℝ} (b : 0<a) : trace a 0= -((D*a:ℝ):ℂ)*Complex.I := by
  simp [trace,anomaly_zero b,ellipse]

theorem trace_one {a : ℝ} (b : 0<a) : trace a 1=(D:ℂ) := by
  simp [trace,anomaly_quarter b,ellipse]

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.radial
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.trace_zero
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.trace_one
