import SolitonClassification.Limits.StressPhase
import SolitonClassification.Limits.Correctors

/-! # Recover the tangent from normalized stress and phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


theorem e_unit (p : 0<z.w t) : ‖z.e t‖=1 := by
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact div_self p.ne'

theorem w_factor (p : 0<z.w t) : z.W t=(z.w t:ℂ)*z.e t := by
  rw [e,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]

theorem frame (p : 0<z.w t) :
    z.e t=((z.m t:ℂ)^2+(z.v t:ℂ)*Complex.I)*z.T t := by
  have u : z.m t^2=z.K t^2/(2*z.w t) := by rw [m,div_pow,z.r_sq]
  rw [e,W,←Complex.ofReal_pow (z.m t),u,v]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.ne']

theorem tangent_phase {s : ℝ} (p : 0<z.w t) (a : M s=z.m t) (b : V s=z.v t) :
    z.T t=z.e t*wave s := by
  rw [z.frame p,wave,a,b]
  have c : (z.m t:ℂ)^4+(z.v t:ℂ)^2=1 := by exact_mod_cast z.normalized p
  linear_combination -z.T t*c+z.T t*(z.v t:ℂ)^2*Complex.I_sq

theorem m_bound (p : 0<z.w t) : |z.m t|≤1 := by
  have u : z.m t^2≤1 := by nlinarith [z.normalized p,sq_nonneg (z.m t^2-1),sq_nonneg (z.v t)]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem clock_error (p : 0<z.w t) :
    |z.clock t/z.h-z.r t/2| ≤ (‖z.D‖*‖z.Y t‖)/(2*z.w t)/z.h := by
  have i := z.hp
  rw [clock,sub_div,show z.h*z.r t/2/z.h=z.r t/2 by field_simp,sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_div,abs_div,abs_of_pos i,abs_of_pos (by positivity : 0<2*z.w t),
    abs_mul]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (z.m_bound p)).trans (z.F_bound t))
    (by positivity)) i.le

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.tangent_phase
#print axioms ClosedSimilarity.Limits.Motion.clock_error
