import SolitonClassification.MomentPhysical
import Mathlib.Analysis.Calculus.Deriv.CompMul

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

/-- Undo a spatial dilation on one time slice, including its labels. -/
def restore (d z : ℝ) (f : ℝ → ℝ) (s : ℝ) := f (d*s)/d-z
def weight (d r : ℝ) (f : ℝ → ℝ) (s : ℝ) := r*f (d*s)

variable {d : ℝ} (u v : ℝ) (x y : ℝ → ℝ)

theorem restore_rate (e : 0<d) :
    deriv (restore d u x)=fun s => deriv x (d*s) := by
  funext s
  unfold restore
  rw [deriv_sub_const,deriv_div_const,deriv_comp_mul_left,smul_eq_mul]
  field_simp

theorem restore_speed (e : 0<d) (s : ℝ) :
    curveSpeed (restore d u x) (restore d v y) s=curveSpeed x y (d*s) := by
  rw [curveSpeed,restore_rate _ _ e,restore_rate _ _ e]
  rfl

theorem restore_normalX (e : 0<d) (s : ℝ) :
    unitNormalX (restore d u x) (restore d v y) s=unitNormalX x y (d*s) := by
  rw [unitNormalX,restore_speed _ _ _ _ e,restore_rate _ _ e]
  rfl

theorem restore_normalY (e : 0<d) (s : ℝ) :
    unitNormalY (restore d u x) (restore d v y) s=unitNormalY x y (d*s) := by
  rw [unitNormalY,restore_speed _ _ _ _ e,restore_rate _ _ e]
  rfl

theorem restore_curvature (e : 0<d) :
    intrinsicCurvature (restore d u x) (restore d v y) =
    weight d d (intrinsicCurvature x y) := by
  funext s
  rw [intrinsicCurvature,restore_speed _ _ _ _ e,restore_rate _ _ e,restore_rate _ _ e,
    deriv_comp_mul_left,deriv_comp_mul_left]
  simp only [weight,intrinsicCurvature,smul_eq_mul]
  ring

theorem restore_arc (e : 0<d) (r : ℝ) (f : ℝ → ℝ) :
    arcDerivative (restore d u x) (restore d v y) (weight d r f)=
      weight d (r*d) (arcDerivative x y f) := by
  funext s
  rw [arcDerivative,restore_speed _ _ _ _ e]
  unfold weight
  rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,arcDerivative]
  ring

theorem restore_force (e : 0<d) (s : ℝ) :
    intrinsicElasticForce (restore d u x) (restore d v y) s=
      d^3*intrinsicElasticForce x y (d*s) := by
  rw [intrinsicElasticForce,restore_curvature _ _ _ _ e,restore_arc _ _ _ _ e,
    restore_arc _ _ _ _ e]
  unfold weight intrinsicElasticForce
  ring

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.restore_speed
#print axioms ClosedSimilarity.ShapeMoments.Images.restore_curvature
#print axioms ClosedSimilarity.ShapeMoments.Images.restore_force
