import LengthGrowth.ActualFlow.ShortSpin
import LengthGrowth.ActualFlow.ShortCurve
noncomputable section
open scoped ComplexConjugate ContDiff
open FreeElasticScalar
namespace LengthGrowth.RotatingFront
open ActualFlow

namespace Profile
variable (a : Profile)

/-- Fixed spatial labels. Rotation is clockwise when the frequency
parameter is positive. The tangential component is kept explicit. -/
def turning (t s : ℝ) : ℂ := a.factor t * a.place s

theorem turning_origin (s : ℝ) : a.turning 0 s = a.place s := by
  simp [turning,factor,dilation,fourthRoot,spin,clock]

theorem turning_space (t s : ℝ) :
    HasDerivAt (a.turning t) (a.factor t * a.direction s) s :=
  (a.place_deriv s).const_mul _

theorem turning_speed {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    speed (a.turning t) s = dilation t := by
  rw [speed,(a.turning_space t s).deriv,norm_mul,a.direction_norm,mul_one,factor,
    norm_mul,a.spin_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dilation_pos ht),mul_one]

theorem turning_regular {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : deriv (a.turning t) s ≠ 0 := by
  apply norm_pos_iff.mp
  change 0 < speed (a.turning t) s
  rw [a.turning_speed ht]
  exact dilation_pos ht

theorem turning_tangent {t : ℝ} (ht : 0 ≤ t) :
    tangent (a.turning t) = fun s => a.spin t * a.direction s := by
  funext s
  have p : (dilation t : ℂ) ≠ 0 := by exact_mod_cast (dilation_pos ht).ne'
  rw [tangent,arcDerivative,a.turning_speed ht,(a.turning_space t s).deriv,
    Complex.real_smul,Complex.ofReal_inv,factor]
  field_simp

theorem turning_curvature {t : ℝ} (ht : 0 ≤ t) :
    curvature (a.turning t) = fun s => a.k s / dilation t := by
  funext s
  rw [curvature,a.turning_tangent ht,a.turning_speed ht]
  have d := (a.direction_deriv s).const_mul (a.spin t)
  rw [d.deriv]
  have unit : (a.spin t * a.direction s) * conj (a.spin t * a.direction s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,a.spin_norm,a.direction_norm]
    norm_num
  rw [show conj (a.spin t * a.direction s) *
      (a.spin t * ((a.k s : ℂ) * Complex.I * a.direction s)) =
      (a.k s : ℂ) * Complex.I * ((a.spin t * a.direction s) *
        conj (a.spin t * a.direction s)) by ring,unit,mul_one]
  simp

theorem turning_gradient {t : ℝ} (ht : 0 ≤ t) :
    curvatureGradient (a.turning t) = fun s => a.p s / dilation t^2 := by
  funext s
  rw [curvatureGradient,arcDerivative,a.turning_curvature ht,a.turning_speed ht,
      ((a.dk s).div_const (dilation t)).deriv,smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

theorem turning_force {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    force (a.turning t) s = a.F s / dilation t^3 := by
  rw [force,curvatureSecond,arcDerivative,a.turning_gradient ht,a.turning_speed ht,
      a.turning_curvature ht,((a.dp s).div_const (dilation t^2)).deriv,smul_eq_mul]
  have hp := dilation_pos ht
  field_simp
  ring

theorem turning_time {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (fun u => a.turning u s)
      ((a.G s / dilation t^3) • tangent (a.turning t) s -
        force (a.turning t) s • normal (a.turning t) s) t := by
  apply ((a.factor_deriv ht).mul_const (a.place s)).congr_deriv
  rw [mul_assoc,a.place_eq,normal,a.turning_tangent ht,a.turning_force ht,
    Complex.real_smul,Complex.real_smul]
  push_cast
  ring

/-- Actual normal velocity, computed from the position and its derivatives. -/
theorem turning_law {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    inner ℝ (deriv (fun u => a.turning u s) t) (normal (a.turning t) s) =
      -force (a.turning t) s := by
  rw [(a.turning_time ht s).deriv,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    tangent_normal_orthogonal,real_inner_self_eq_norm_sq,
    normal_unit (a.turning_regular ht)]
  ring

end Profile

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Profile.turning_law
