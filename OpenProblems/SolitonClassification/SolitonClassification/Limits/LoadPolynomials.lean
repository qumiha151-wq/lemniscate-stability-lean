import SolitonClassification.Limits.PhaseFactors

/-! # Pure and rotational parts of the dimensionless vector field -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

def Z := d.x*V₀+d.y*U
def W := d.Z*V₀
def R := d.Z*U
def phase := (1/2:ℝ) • (d.Z*M₀)
def dx := d.a • U-d.y*d.R+(1/2:ℝ) • (d.x*d.W)
def dy := d.x*d.R-d.a • V₀+(1/2:ℝ) • (d.y*d.W)
def dE := (2*d.a) • (d.x*U-d.y*V₀)+(d.E-d.c • (1:Test))*d.W

theorem cost_Z : d.Cost d.Z 1 6 :=
  ((d.cost_x.mul d.cost_V (by norm_num)).add
    (d.cost_y.mul d.cost_U (by norm_num))).mono le_rfl (by norm_num)

theorem cost_W : d.Cost d.W 1 6 := by
  exact (d.cost_Z.mul d.cost_V (by norm_num)).mono (by decide) (by norm_num)

theorem cost_R : d.Cost d.R 1 6 := by
  exact (d.cost_Z.mul d.cost_U (by norm_num)).mono (by decide) (by norm_num)

theorem cost_angle : d.Cost d.phase 1 6 :=
  ((d.cost_Z.mul d.cost_M (by norm_num)).smul _).mono le_rfl (by norm_num)

theorem a_norm : |d.a|≤1 := by rw [abs_of_pos d.ap];exact d.cap

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_Z
#print axioms ClosedSimilarity.Limits.Exponential.Frame.cost_angle
