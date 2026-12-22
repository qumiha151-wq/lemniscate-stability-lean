import Migration.Carrier.Frequency.CellOrtho
import Migration.Carrier.BlochEstimate

/-! # The actual curvature potential and divergence coefficient of the carrier Jacobi operator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

def jacU (x : ℝ) : ℂ := ((3*(p x)^2 - (k x)^4/2:ℝ):ℂ)
def jacV (x : ℝ) : ℂ := ((5/2*(k x)^2:ℝ):ℂ)
def jacVd (x : ℝ) : ℂ := ((5*k x*p x:ℝ):ℂ)

theorem jacU_smooth : SmoothCell jacU := by
  constructor
  · intro x
    simp only [jacU,k_period x,p_period x]
  · exact Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun x => (3:ℝ)*(p x)^2 - (k x)^4/2) from
        (contDiff_const.mul (p_smooth.pow 2)).sub ((k_smooth.pow 4).div_const _))

theorem jacV_smooth : SmoothCell jacV := by
  constructor
  · intro x
    simp only [jacV,k_period x]
  · exact Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun x => (5/2:ℝ)*(k x)^2) from contDiff_const.mul (k_smooth.pow 2))

theorem jacV_deriv (x : ℝ) : HasDerivAt jacV (jacVd x) x := by
  have a : HasDerivAt (fun y => (5/2:ℝ)*(k y)^2) (5*k x*p x) x := by
    convert ((k_d x).pow 2).const_mul (5/2) using 1
    all_goals try rfl
    all_goals norm_num
    all_goals ring
  exact a.ofReal_comp

theorem jacVd_cont : Continuous jacVd :=
  Complex.continuous_ofReal.comp ((continuous_const.mul k_cont).mul p_cont)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.jacU_smooth
#print axioms MigrationGeometry.Carrier.Frequency.jacV_smooth
#print axioms MigrationGeometry.Carrier.Frequency.jacV_deriv
