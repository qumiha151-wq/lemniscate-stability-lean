import SolitonClassification.Limits.ContinuousForcing

/-! # Cancel the small parameter before integrating on a support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem regular : (arc g).Regular :=
  ⟨X_cont g true,Y_cont g,p.slow.w_c,
    continuous_const.mul (continuous_const.mul g.time.symm.continuous),
    continuous_iff_continuousAt.mpr fun t => (cumulative_d (twist_cont g) t).continuousAt,
    g.live⟩

theorem force_cont :
    Continuous (fun t => (arc g).forcing p.H⁻¹ (ex p t) (ey p t) t) := by
  have v : Continuous p.slow.cosine :=
    continuous_iff_continuousAt.mpr fun t => (p.slow.cosine_d (g.live t)).continuousAt
  have i : Continuous p.slow.v :=
    continuous_iff_continuousAt.mpr fun t => (p.slow.v_relative (g.live t)).continuousAt
  exact (arc g).forcing_cont _ (regular g)
    ((continuous_const.mul v).add (continuous_const.mul i))
    ((continuous_const.mul i).add (continuous_const.mul v))

def main (t : ℝ) := ((speed p true t/p.slow.w t:ℝ):ℂ)*(arc g).remainder t
def extra (t : ℝ) := ((p.H^2*speed p true t:ℝ):ℂ)*(arc g).forcing p.H⁻¹ (ex p t) (ey p t) t

theorem flux_d (t : ℝ) :
    HasDerivAt (fun t => (p.H:ℂ)^2*(arc g).argument p.H⁻¹ t) (main g t+extra g t) t := by
  apply ((corrected_d g t).const_mul _).congr_deriv
  rw [main,extra]
  push_cast
  have i := Complex.ofReal_ne_zero.mpr p.Hp.ne'
  have j := Complex.ofReal_ne_zero.mpr (g.live t).ne'
  field_simp

theorem speed_cont (g : p.slow.Chart) : Continuous (speed p true) :=
  continuous_const.div p.slow.w_c.sqrt (fun t => (s_pos g t).ne')

theorem main_cont : Continuous (main g) :=
  (Complex.continuous_ofReal.comp
    ((speed_cont g).div p.slow.w_c fun t => (g.live t).ne')).mul
    ((arc g).remainder_cont (regular g))

theorem extra_cont : Continuous (extra g) :=
  (Complex.continuous_ofReal.comp ((speed_cont g).const_mul _)).mul (force_cont g)

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.regular
#print axioms ClosedSimilarity.Limits.Selected.Physical.flux_d
#print axioms ClosedSimilarity.Limits.Selected.Physical.main_cont
#print axioms ClosedSimilarity.Limits.Selected.Physical.extra_cont
