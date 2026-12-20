import SolitonClassification.Ray.ReturnMotion

/-! # The scaled trajectory satisfies the slow-system hypotheses exactly -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} (z : Run L q c)

def motion : Motion where
  h := z.R^6
  hp := pow_pos z.pos _
  D := 1
  Y t := z.x.path z.R (1+t)
  T t := z.x.T (z.time t)
  K t := z.x.k (z.time t)/z.R^3
  J t := z.x.v (z.time t)/z.R^6
  F t := z.x.F (z.time t)/z.R^3
  unit t := z.x.norm_T _
  dY t := by
    have p := z.nc
    apply (((z.x.dX _).scomp t (z.dt t)).div_const ((z.R:ℂ)^3)).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_pow]
    field_simp
  dT t := by
    have p := z.nc
    apply ((z.x.dT _).scomp t (z.dt t)).congr_deriv
    rw [Complex.real_smul]
    push_cast
    field_simp
  dK t := by
    have r := z.pos
    apply (((z.x.dk _).comp t (z.dt t)).div_const (z.R^3)).congr_deriv
    field_simp
  dJ t := by
    have r := z.pos
    apply (((z.x.dv _).comp t (z.dt t)).div_const (z.R^6)).congr_deriv
    field_simp
  project := z.project

theorem motionW (t : ℝ) : z.motion.W t = z.x.force z.R (1+t) := by
  unfold Motion.W Shot.force Shot.S
  simp only [motion,time]
  push_cast
  have p := z.nc
  field_simp

theorem motionY (t : ℝ) : z.motion.Y t = z.x.path z.R (1+t) := rfl

theorem lower {t : ℝ} (h : t ∈ Icc 0 (c/4)) : c/2*t ≤ ‖z.motion.W t‖ := by
  rw [z.motionW]
  exact le_trans (le_add_of_nonneg_left (by unfold threshold; positivity)) (z.passage.linear h)

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.motion
#print axioms ClosedSimilarity.Limits.Ray.Run.motionW
#print axioms ClosedSimilarity.Limits.Ray.Run.lower
