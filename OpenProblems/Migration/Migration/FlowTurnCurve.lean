import Migration.FlowTurnBound

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
namespace Code
variable (u : Code) (x : ℝ)

def T : ℂ := ⟨-x,1⟩
def W := u.H x • T x
def G := (u.H x*(1+x^2))⁻¹ • T x
def curve := ∫ z in (0:ℝ)..x, (u.H z)^2 • T z

theorem dt : HasDerivAt T (-1:ℂ) x := by
  apply Plane.Tip.parts
  · simp only [Complex.neg_re,Complex.one_re]
    exact (hasDerivAt_id' x).neg
  · simp only [Complex.neg_im,Complex.one_im,neg_zero]
    exact hasDerivAt_const _ 1

theorem dh : HasDerivAt u.H (u.v/(1+x^2)) x := by
  convert ((Real.hasDerivAt_arctan x).const_mul u.v).const_add u.h using 1 <;> try rfl
  ring

theorem dw : HasDerivAt u.W (u.H x • (u.v • u.G x - 1)) x := by
  convert (u.dh x).smul (dt x) using 1 <;> try rfl
  have h := u.pos x
  unfold G
  rw [smul_sub,smul_smul,smul_smul,smul_neg,show
    u.H x * u.v * (u.H x * (1+x^2))⁻¹ = u.v/(1+x^2) by field_simp]
  abel

theorem dcurve : HasDerivAt u.curve ((u.H x)^2 • T x) x := by
  have d : Continuous (fun z => (u.H z)^2 • T z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (((u.dh z).pow 2).smul (dt z)).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable 0 x)
    d.stronglyMeasurable.stronglyMeasurableAtFilter d.continuousAt

theorem speed : ‖u.G x‖^2 = (u.H x^2 * (1+x^2))⁻¹ := by
  have h := u.pos x
  have m : 0 < 1+x^2 := by positivity
  have n : ‖T x‖^2 = 1+x^2 := by
    rw [← Plane.sq,Plane.scal]
    simp [T,pow_two,add_comm]
  rw [G,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos h m)),mul_pow,n]
  field_simp

theorem dual : u.W x = (‖u.G x‖^2)⁻¹ • u.G x := by
  have h := u.pos x
  have m : 0 < 1+x^2 := by positivity
  rw [u.speed,inv_inv,G,W,smul_smul]
  congr 1
  field_simp

theorem up : 0 < (u.W x).im := by
  rw [W,Complex.smul_im,smul_eq_mul,show (T x).im = 1 from rfl,mul_one]
  exact u.pos x
end Code

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Code.dw
#print axioms MigrationGeometry.Chart.Turn.Code.dual
#print axioms MigrationGeometry.Chart.Turn.Code.dcurve
