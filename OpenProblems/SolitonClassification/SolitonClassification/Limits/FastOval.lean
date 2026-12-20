import SolitonClassification.Limits.GeometricExponential
import SolitonClassification.AngleSplit

/-! # The fast oscillator with unit energy and the primitive based at its crest -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

/-- The oscillator in the convention with maximum √2.
The phase used by Branch has period cycle, so the paper's phase is √2 times it. -/
def u := mW^2
def U := (√2:ℝ) • mW
def r := (√2:ℝ) • invert u
def h := avg (r^2)
def G := U*vW

def Diff (f g : Wave) := ∀ x, HasDerivAt (atPhase f) (√2*atPhase g x) x

theorem oval_wave (t : ℝ) : atPhase u t^2+atPhase vW t^2=1 := by
  change (atPhase mW t^2)^2+atPhase vW t^2=1
  rw [at_m,at_v,←pow_mul];exact oval _

theorem u_nn (t : ℝ) : 0≤atPhase u t := sq_nonneg (atPhase mW t)

theorem U_sq (t : ℝ) : atPhase U t^2=2*atPhase u t := by
  change (√2*atPhase mW t)^2=2*atPhase mW t^2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem U_d : Diff U vW := by
  intro x
  change HasDerivAt (fun t => √2*atPhase mW t) _ x
  simp only [at_m,at_v]
  simpa only [Function.comp_def,mul_one] using
    (((M_d _).comp x ((hasDerivAt_id' x).add_const crest)).const_mul (√2))

theorem v_d : Diff vW (-(U*u)) := by
  intro x
  change HasDerivAt (atPhase vW) (√2* -(√2*atPhase mW x*atPhase mW x^2)) x
  simp only [funext at_v,at_m]
  apply ((V_d _).comp x ((hasDerivAt_id' x).add_const crest)).congr_deriv
  linear_combination M (x+crest)^3*Real.sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem r_d : Diff r (u-γ • (1:Wave)) := by
  intro x
  change HasDerivAt (fun t => √2*atPhase (invert u) t) (√2*(atPhase u x-γ*1)) x
  rw [invert_at,mul_one]
  have e := (centered_d u x).const_mul (√2)
  rw [show avg u=γ from m_two] at e
  exact e

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.U_d
#print axioms ClosedSimilarity.Limits.Selected.v_d
#print axioms ClosedSimilarity.Limits.Selected.r_d
