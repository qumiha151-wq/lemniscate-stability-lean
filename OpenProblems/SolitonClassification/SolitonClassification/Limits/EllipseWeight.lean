import SolitonClassification.Limits.SpeedFloor
import SolitonClassification.Limits.LengthScale

/-! # The ellipse weight in the angular parametrization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def ratio (Y : ℝ → ℂ) := ‖Y 0‖/D
def ovalWeight (r x : ℝ) := √(cos x^2+r^2*sin x^2)

theorem weight_cont (r : ℝ) : Continuous (ovalWeight r) := by
  unfold ovalWeight;fun_prop

theorem weight_period (r : ℝ) : Function.Periodic (ovalWeight r) (2*π) := by
  intro x
  simp only [ovalWeight,cos_add_two_pi,sin_add_two_pi]

theorem weight_sq (r x : ℝ) : ovalWeight r x^2=cos x^2+r^2*sin x^2 :=
  Real.sq_sqrt (by positivity)

theorem weight_lower (r x : ℝ) : |cos x| ≤ ovalWeight r x := by
  rw [ovalWeight,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

theorem weight_upper {r : ℝ} (h : r∈Icc (0:ℝ) 1) (x : ℝ) : ovalWeight r x ≤ 1 := by
  rw [ovalWeight,Real.sqrt_le_one]
  linarith [sin_sq_add_cos_sq x,mul_le_of_le_one_left (sq_nonneg (sin x))
    (show r^2≤1 by nlinarith [h.1,h.2])]

theorem Ellipse.ratio_bounds {Y W : ℝ → ℂ} (a : Ellipse Y W) : ratio Y∈Ioc (0:ℝ) 1 :=
  ⟨div_pos a.1 D_pos,(div_le_one D_pos).mpr a.2.1⟩

theorem Ellipse.weight {Y W : ℝ → ℂ} (a : Ellipse Y W) (x : ℝ) :
    radius W x=ovalWeight (ratio Y) (angleFrom W 0 x) := by
  let t := angleFrom W 0 x
  have e := (a.2.2.2.2.2.2 x).2.2
  have k : ‖companion W x‖^2=D^2*cos t^2+‖Y 0‖^2*sin t^2 := by
    rw [e,mul_comm (companion W 0),mul_comm (Y 0),←Complex.real_smul,←Complex.real_smul,
      norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,a.2.2.2.1,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,a.2.2.1]
    unfold t D;ring
  rw [companion_norm,mul_pow] at k
  apply (sq_eq_sq₀ (radius_pos (a.2.2.2.2.2.2 x).1).le (Real.sqrt_nonneg _)).mp
  change radius W x^2 = ovalWeight (ratio Y) t^2
  rw [weight_sq,ratio]
  apply mul_left_cancel₀ (pow_ne_zero 2 D_pos.ne')
  rw [mul_add,←mul_assoc (D^2) ((‖Y 0‖/D)^2),←mul_pow D (‖Y 0‖/D),mul_div_cancel₀ _ D_pos.ne']
  exact k

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.ratio_bounds
#print axioms ClosedSimilarity.Limits.Ellipse.weight
