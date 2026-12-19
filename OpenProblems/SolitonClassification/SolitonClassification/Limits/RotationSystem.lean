import SolitonClassification.Limits.Momentum

/-! # Harmonic motion after changing the clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def omega0 := √(γ/3)
theorem omega0_pos : 0<omega0 := Real.sqrt_pos.mpr (div_pos γ_pos (by norm_num))
theorem freq : 3*omega0^2=γ := by
  rw [omega0,Real.sq_sqrt (div_pos γ_pos (by norm_num)).le];ring

def companion (W : ℝ → ℂ) (x : ℝ) : ℂ := 3*(omega0:ℂ)*momentum W x
def angular (W : ℝ → ℂ) (x : ℝ) := omega0/radius W x

theorem projection_cancel (E Y : ℂ) (h : ‖E‖=1) :
    let U := -(E^2*conj Y+3*Y)/6
    3*U-E^2*conj U= -4*Y/3 := by
  have g : (E*conj E)^2=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,one_pow]
  dsimp only
  simp only [map_neg,map_div₀,map_mul,map_add,map_pow,map_ofNat,starRingEnd_self_apply]
  linear_combination Y/6*g

theorem companion_norm (W : ℝ → ℂ) (x : ℝ) :
    ‖companion W x‖=3*omega0*radius W x := by
  rw [companion,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos omega0_pos,momentum_norm]

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem companion_d (h : 0<‖W x‖) :
    HasDerivAt (companion W) (-(angular W x:ℂ)*Y x) x := by
  apply ((momentum_d (a.stress_rate h) h).const_mul (3*(omega0:ℂ))).congr_deriv
  rw [projection_cancel _ _ (axis_unit h),angular,Complex.ofReal_div]
  ring

theorem position_d (h : 0<‖W x‖) :
    HasDerivAt Y ((angular W x:ℂ)*companion W x) x := by
  have u : 3*(omega0:ℂ)^2=γ := by exact_mod_cast freq
  have v : (radius W x:ℂ)^2=‖W x‖ := by exact_mod_cast radius_sq W x
  have i := Complex.ofReal_ne_zero.mpr (radius_pos h).ne'
  apply (a.velocity h).congr_deriv
  rw [axis,angular,companion,momentum,Complex.ofReal_div,←u,←v]
  field_simp
end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.position_d
#print axioms ClosedSimilarity.Limits.Convergence.companion_d
