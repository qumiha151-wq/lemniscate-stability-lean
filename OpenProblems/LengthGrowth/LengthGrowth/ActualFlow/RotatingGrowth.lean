import LengthGrowth.ActualFlow.RotatingBalance
import LengthGrowth.EnergyDecay

noncomputable section
open Filter Topology Set
namespace LengthGrowth.RotatingFront

/-- Spectral gap of the asymptotic fourth-order operator. -/
theorem tail_gap (x : ℝ) : 7/16 ≤ x^4-5/2*x^2+2 := by
  nlinarith only [sq_nonneg (x^2-5/4)]

/-- The reflection defect stays zero. -/
theorem seam {q : ℝ → ℝ} (start : q 0 = 0)
    (law : ∀ x, 0 ≤ x → HasDerivAt q (-q x/2) x) {t : ℝ} (ht : 0 ≤ t) :
    q t = 0 := by
  let Q (x : ℝ) := Real.exp (x/2)*q x
  have h (x : ℝ) (hx : 0 ≤ x) : HasDerivAt Q 0 x := by
    apply ((((hasDerivAt_id' x).div_const 2).exp).mul (law x hx)).congr_deriv
    ring
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := Q)
    (f' := fun _ => (0:ℝ)) ht (fun x hx => (h x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => h x hx.1.le) (continuous_const.intervalIntegrable ..)
  simpa [Q,start,Real.exp_ne_zero] using u.symm

/-- The initial normalized drift from four equal arcs, including the error
from using the RMS curvature in place of the circular curvature. -/
theorem drift {m L Q E J B D : ℝ} (ml : m^2*L=L+Q)
    (prod : m*D= -E+m^2/2*B) (exc : J=E-B/2-Q/4) :
    L*(m*D+J) = Q/2*(B-L/2) := by
  linear_combination L*prod + L*exc + B/2*ml

/-- Convert a bounded offset of a translating end into physical growth.
Here u is the similarity time at physical time t. -/
def clock (t : ℝ) := Real.log (1+2*t)/2

theorem clock_top : Tendsto clock atTop atTop := by
  have h₁ : Tendsto (fun t : ℝ => 1+2*t) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨0, fun x hx => by
      change x ≤ 1+2*x
      linarith⟩) tendsto_id
  exact (Real.tendsto_log_atTop.comp h₁).atTop_div_const (by norm_num : (0:ℝ)<2)

/-- L is the length in physical units and r is the signed displacement
of the moving endpoint from the linear asymptote in similarity time. -/
theorem growth {L r : ℝ → ℝ} {w b : ℝ} (hw : 0 < w)
    (off : Tendsto r atTop (𝓝 b))
    (model : ∀ᶠ t in atTop, L t = 4 * FreeElasticScalar.fourthRoot (1+2*t) *
      (w*clock t + r (clock t))) :
    Tendsto (fun t => L t / FreeElasticScalar.fourthRoot (1+2*t)) atTop atTop ∧
    Tendsto (fun t => L t / (FreeElasticScalar.fourthRoot (1+2*t)*Real.log (1+2*t)))
      atTop (𝓝 (2*w)) := by
  have e := off.comp clock_top
  have pos : ∀ᶠ t : ℝ in atTop, 0 < FreeElasticScalar.fourthRoot (1+2*t) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold FreeElasticScalar.fourthRoot
    positivity
  constructor
  · apply Tendsto.congr' _ (((clock_top.const_mul_atTop hw).atTop_add e).const_mul_atTop
      (by norm_num : (0:ℝ)<4))
    filter_upwards [pos,model] with t ht eq
    dsimp only [Function.comp_apply]
    rw [eq]
    field_simp
  · have z := e.div_atTop clock_top
    have a : Tendsto (fun t => 2*(w+r (clock t)/clock t)) atTop (𝓝 (2*w)) := by
      simpa only [Function.comp_apply,add_zero] using
        (tendsto_const_nhds (x := w) |>.add z).const_mul (2:ℝ)
    apply a.congr'
    filter_upwards [pos,model,clock_top.eventually (eventually_gt_atTop 0)] with t ht eq hp
    rw [eq,show Real.log (1+2*t) = 2*clock t by unfold clock; ring]
    field_simp
    ring

end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.growth
