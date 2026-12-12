import LengthGrowth.ActualFlow.RotatingPhysical
import LengthGrowth.ActualFlow.RotatingFrame
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Filter Topology Set MeasureTheory FreeElasticScalar
namespace LengthGrowth.RotatingFront

/-- Handles a trace which is only continuous at the initial time. -/
theorem seam_of_trace {q : ℝ → ℝ} (start : q 0 = 0) (hc : ContinuousWithinAt q (Ici 0) 0)
    (law : ∀ x, 0 < x → HasDerivAt q (-q x/2) x) {t : ℝ} (ht : 0 ≤ t) :
    q t = 0 := by
  let Q (x : ℝ) := Real.exp (x/2)*q x
  have h (x : ℝ) (hx : 0 < x) : HasDerivAt Q 0 x := by
    apply ((((hasDerivAt_id' x).div_const 2).exp).mul (law x hx)).congr_deriv
    ring
  have cont : ContinuousOn Q (Icc 0 t) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|hp
    · exact (((((hasDerivAt_id' _).div_const 2).exp).continuousAt.continuousWithinAt).mul
        (hc.mono Icc_subset_Ici_self))
    · exact (h x hp).continuousAt.continuousWithinAt
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := Q)
    (f' := fun _ => (0:ℝ)) ht cont (fun x hx => h x hx.1) (continuous_const.intervalIntegrable ..)
  simpa [Q,start,Real.exp_ne_zero] using u.symm

namespace Frame.Evolution
variable (e : Evolution)

def totalLength (t : ℝ) :=
  4 * fourthRoot (1+2*t) * (e.arc (clock t)).l

/-- From a smooth normalized quarter evolution, an initial closing condition
and an integrable perturbation of the terminal drift. Existence of this
evolution is a separate analytic step. -/
theorem closing_and_growth {w : ℝ} (hw : 0 < w) (s : ℝ)
    (start : e.Q 0 = 0)
    (decay : IntegrableOn (fun x => -(e.arc x).G (e.arc x).l-w) (Ioi 0)) :
    (∀ t : ℝ, 0 ≤ t → e.Q t = 0 ∧ e.angle t = e.angle 0) ∧
    Tendsto (fun t => e.totalLength (t+s)/(fourthRoot t*Real.log t))
      atTop (𝓝 (2*w*fourthRoot 2)) ∧
    ∀ C : ℝ, ∀ᶠ t in atTop, C*fourthRoot t < e.totalLength (t+s) := by
  refine ⟨fun t ht => ⟨seam start (fun _ h => e.projection_law h) ht,e.axis_fixed ht⟩,?_⟩
  let r (x : ℝ) := (e.arc x).l-w*x
  have dr : ∀ x ∈ Ioi (0:ℝ), HasDerivAt r (-(e.arc x).G (e.arc x).l-w) x := by
    intro x hx
    apply ((e.dl x (le_of_lt hx)).sub ((hasDerivAt_id' x).const_mul w)).congr_deriv
    simp
  have hr := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi dr decay
  apply physical_growth s hw hr
  filter_upwards with t
  simp [totalLength,r]

end Frame.Evolution
end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.Frame.Evolution.closing_and_growth
