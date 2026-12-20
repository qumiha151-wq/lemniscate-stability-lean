import SolitonClassification.Sheets.ArbitraryStart

/-! # Differentiate the continuous relative angle even at curvature zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem spin_d (s : ℝ) : HasDerivAt spin (Complex.I*spin s) s := by
  apply (((hasDerivAt_id' s).ofReal_comp).mul_const Complex.I).cexp.congr_deriv
  simp [spin,mul_comm]

theorem wave_heading (s : ℝ) : waveAngle s=cumulative (fun t => 2*M (t+crest)) s := by
  let f t := 2*M (t+crest)
  have c : Continuous f := continuous_const.mul (M_c.comp (continuous_id'.add_const _))
  have y : Continuous (cumulative f) :=
    continuous_iff_continuousAt.mpr fun x => (cumulative_d c x).continuousAt
  have e (t : ℝ) : relative t=spin (cumulative f t) := by
    let g u := relative u/spin (cumulative f u)
    have d (x : ℝ) : HasDerivAt g 0 x := by
      have k := (((cumulative_d c x).ofReal_comp).mul_const Complex.I).cexp
      apply ((relative_d _).div k (Complex.exp_ne_zero _)).congr_deriv
      simp only [f,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    have j := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
      (fun x => (d x).deriv) t 0
    have a : g 0=1 := by simp [g,relative_eq,waveAngle,cumulative,crest_data.2,spin_zero]
    rw [a] at j
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp j
  apply sub_eq_zero.mp
  apply Profile.unwrapped (waveAngle_c.sub y) _ _ s
  · simp [waveAngle,cumulative,crest_data.2]
  intro t
  simp only [Pi.sub_apply]
  rw [sub_eq_add_neg,spin_add,←relative_eq,e,←spin_add,add_neg_cancel,spin_zero]

theorem wave_heading_d (s : ℝ) : HasDerivAt waveAngle (√2*atPhase U s) s := by
  rw [funext wave_heading,U,at_scale,at_m,←mul_assoc,Real.mul_self_sqrt (by norm_num)]
  exact cumulative_d (continuous_const.mul (M_c.comp (continuous_id'.add_const _))) s

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.wave_heading_d
