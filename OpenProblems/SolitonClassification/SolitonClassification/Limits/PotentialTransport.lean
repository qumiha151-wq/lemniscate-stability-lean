import SolitonClassification.Limits.SignalCovariance

/-! # Both sets of measurements come from increments of one periodic function -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)
variable {d : ℝ} (b : p.SectionAt d)
include b

def observedAt (d : ℝ) := Response.full p.slow.rate p.perturbation (shiftState g d)
def functionAt (q d t : ℝ) :=
  spin (-(2*origin g d))*potential (viewArc g) q p.H (atTime g d t)

theorem recorded (t : ℝ) :
    observedAt g d t=measured ((viewArc g).x (atTime g d t)) ((viewArc g).y (atTime g d t))
      ((viewArc g).w (atTime g d t)) (clockFactor g d t) (relative g d t) p.perturbation := by
  change record p.slow.rate p.perturbation (slowData g d) t=_
  rw [record,relative_eq g b,data_at g b];rfl

theorem transport (q t : ℝ) :
    HasDerivAt (functionAt g q d)
      (Averaging.value (flux q (observedAt g d t)) (p.slow.rate*t)) t := by
  apply (((centered_d g q (atTime g d t)).scomp t (time_rate g d t)).const_mul
    (spin (-(2*origin g d)))).congr_deriv
  rw [recorded g b,relative,clockFactor,covariance,Complex.real_smul,
    value_same (a:=sample_at g b t)]
  rw [Averaging.value,Averaging.value,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
  rfl

theorem reading_c (q : ℝ) : Continuous (fun t => flux q (observedAt g d t)) := by
  have k : Continuous (observedAt g d) := record_c p.slow.rate p.perturbation (data_c g b)
  apply continuous_iff_continuousAt.mpr
  intro s
  have h : height (observedAt g d s)≠0 := by
    rw [recorded g b]
    change (viewArc g).w _≠0
    rw [view_w];exact (g.live _).ne'
  exact (flux_cd q h).continuousAt.comp k.continuousAt

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.recorded
#print axioms ClosedSimilarity.Limits.Profile.transport
#print axioms ClosedSimilarity.Limits.Profile.reading_c
