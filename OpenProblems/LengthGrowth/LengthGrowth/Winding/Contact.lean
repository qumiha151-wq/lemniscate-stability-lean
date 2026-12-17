import LengthGrowth.Winding.Accumulation

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
variable {a : Profile}

def U (a : Profile) (s : ℝ) := (body a s).re
def V (a : Profile) (s : ℝ) := (body a s).im

theorem force_id (a : Profile) (s : ℝ) :
    a.F s = a.w * U a s - V a s/2 := by
  have e : factor a * body a s = (a.G s:ℂ) - (a.F s:ℂ)*Complex.I := by
    rw [body,← mul_assoc,mul_inv_cancel₀ (show factor a ≠ 0 from a.D_ne), one_mul]
  have h := congrArg Complex.im e
  unfold factor at h
  norm_num [Complex.mul_im] at h
  unfold U V
  linarith

theorem u_deriv (ha : Matching.Front a) (s : ℝ) :
    HasDerivAt (U a) (1 + a.k s * V a s) s := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((body_law ha).law s)).congr_deriv
  simp [V,Complex.mul_re,Complex.mul_im]

theorem v_deriv (ha : Matching.Front a) (s : ℝ) :
    HasDerivAt (V a) (-a.k s * U a s) s := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((body_law ha).law s)).congr_deriv
  simp [U,Complex.mul_re,Complex.mul_im]

/-- Successive derivatives of half the squared distance to the origin. -/
def level (a : Profile) (r s : ℝ) := ((U a s)^2 + (V a s)^2 - r^2)/2
def accel (a : Profile) (s : ℝ) := 1 + a.k s * V a s
def third (a : Profile) (s : ℝ) := a.p s * V a s - (a.k s)^2 * U a s
def fourth (a : Profile) (s : ℝ) :=
  (a.F s - a.k s^3/2)*V a s - 3*a.k s*a.p s*U a s - a.k s^2 * accel a s

theorem level_d (ha : Matching.Front a) (r s : ℝ) :
    HasDerivAt (level a r) (U a s) s := by
  apply (((((u_deriv ha s).pow 2).add ((v_deriv ha s).pow 2)).sub_const
    (r^2)).div_const 2).congr_deriv
  ring

theorem accel_d (ha : Matching.Front a) (s : ℝ) :
    HasDerivAt (accel a) (third a s) s := by
  apply (((a.dk s).mul (v_deriv ha s)).const_add 1).congr_deriv
  unfold third
  ring

theorem third_d (ha : Matching.Front a) (s : ℝ) :
    HasDerivAt (third a) (fourth a s) s := by
  apply (((a.dp s).mul (v_deriv ha s)).sub
    (((a.dk s).pow 2).mul (u_deriv ha s))).congr_deriv
  unfold fourth accel
  rw [Pi.pow_apply]
  ring

theorem fourth_c (ha : Matching.Front a) (s : ℝ) : ContinuousAt (fourth a) s := by
  exact (((a.dF s).continuousAt.sub (((a.dk s).continuousAt.pow 3).div_const 2)).mul
    (v_deriv ha s).continuousAt).sub ((((continuousAt_const.mul (a.dk s).continuousAt).mul
    (a.dp s).continuousAt).mul (u_deriv ha s).continuousAt)) |>.sub
    (((a.dk s).continuousAt.pow 2).mul (accel_d ha s).continuousAt)

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.force_id
#print axioms LengthGrowth.Winding.level_d
#print axioms LengthGrowth.Winding.accel_d
#print axioms LengthGrowth.Winding.third_d
#print axioms LengthGrowth.Winding.fourth_c
