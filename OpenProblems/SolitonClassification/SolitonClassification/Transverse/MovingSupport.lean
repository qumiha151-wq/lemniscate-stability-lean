import SolitonClassification.Ray.InflectionMinimum

/-! # Scaled normal and tangential support on a pure return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

abbrev flow := p.z.motion
def support (t : ℝ) := p.z.x.G (p.z.time t) / p.z.R^3

theorem frameY (t : ℝ) :
    p.flow.Y t = ((p.support t:ℂ)-p.flow.F t*Complex.I)*p.flow.T t := by
  have r := p.z.nc
  change p.z.x.X (p.z.time t)/(p.z.R:ℂ)^3 =
    (_-((p.z.x.F (p.z.time t)/p.z.R^3:ℝ):ℂ)*Complex.I)*p.z.x.T (p.z.time t)
  unfold support Shot.X
  push_cast
  field_simp

theorem support_bound (t : ℝ) : |p.support t| ≤ ‖p.flow.Y t‖ := by
  rw [p.frameY,norm_mul,p.flow.unit,mul_one]
  simpa using Complex.abs_re_le_norm ((p.support t:ℂ)-p.flow.F t*Complex.I)

theorem support_d (t : ℝ) :
    HasDerivAt p.support (1 - p.flow.h*p.flow.K t*p.flow.F t) t := by
  have r := p.z.pos
  apply (((p.z.x.dG _).comp t (p.z.dt t)).div_const (p.z.R^3)).congr_deriv
  simp only [flow,Run.motion]
  field_simp

theorem load_d (t : ℝ) :
    HasDerivAt p.flow.F (p.flow.h*p.flow.K t*p.support t) t := by
  have r := p.z.pos
  apply (((p.z.x.dF _).comp t (p.z.dt t)).div_const (p.z.R^3)).congr_deriv
  simp only [flow,Run.motion,support]
  field_simp

theorem live {t : ℝ} (i : t ∈ Icc 0 rightTime) : 0 < p.flow.w t :=
  p.z.floor_pos.trans (p.clear t i)

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.frameY
#print axioms ClosedSimilarity.Limits.Ray.Trip.load_d
