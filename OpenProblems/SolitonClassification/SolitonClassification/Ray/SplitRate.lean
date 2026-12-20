import SolitonClassification.Ray.PhysicalRate

/-! # A quantitative outward bound and exact transport of the return integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem radial_integral (v : initialCost L ≤ p.z.R) :
    |∫ s in (0:ℝ)..p.z.R^3, p.rate s| ≤ 2*p.z.R^4 := by
  have h := p.z.pos
  have b : ∀ s ∈ uIoc (0:ℝ) (p.z.R^3), ‖p.rate s‖ ≤ 2*p.z.R := by
    rw [uIoc_of_le (by positivity : 0 ≤ p.z.R^3)]
    intro s i
    rw [Real.norm_eq_abs,rate,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [p.z.outward_stress v (Ioc_subset_Icc_self i)]⟩
  have d := intervalIntegral.norm_integral_le_of_norm_le_const b
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : 0 < p.z.R^3)] at d
  exact d.trans_eq (by ring)

theorem motion_rate (t : ℝ) :
    p.rate (p.z.R^3*t+p.z.R^3) = p.z.R^3*p.z.motion.r t := by
  have b := p.z.pos
  rw [Motion.r,Motion.w,Run.motionW,Shot.force,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos b,← mul_div_assoc,Real.sqrt_div (by positivity),
    show p.z.R^6 = (p.z.R^3)^2 by ring,Real.sqrt_sq (by positivity),
    mul_div_cancel₀ _ (by positivity : p.z.R^3 ≠ 0),rate,
    show p.z.R^3*t+p.z.R^3 = p.z.R^3*(1+t) by ring]

theorem return_integral :
    (∫ s in p.z.R^3..p.half, p.rate s) =
      p.z.R^6*(∫ t in (0:ℝ)..p.t,p.z.motion.r t) := by
  have b := p.z.pos
  have v := intervalIntegral.integral_comp_mul_add p.rate (a:=0) (b:=p.t)
    (by positivity : p.z.R^3 ≠ 0) (p.z.R^3)
  simp_rw [p.motion_rate] at v
  rw [intervalIntegral.integral_const_mul,mul_zero,zero_add,smul_eq_mul,
    show p.z.R^3*p.t+p.z.R^3=p.half by unfold half Run.time;ring] at v
  rw [show p.z.R^6 = p.z.R^3*p.z.R^3 by ring,mul_assoc, v,mul_inv_cancel_left₀ (by positivity)]

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.return_integral
#print axioms ClosedSimilarity.Limits.Ray.Trip.radial_integral
