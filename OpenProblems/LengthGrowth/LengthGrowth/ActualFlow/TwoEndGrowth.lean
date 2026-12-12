import LengthGrowth.ActualFlow.RotatingEndpoint
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Filter Topology Set MeasureTheory FreeElasticScalar
namespace LengthGrowth.RotatingFront

theorem drift_integrable {g : ℝ → ℝ} {η : ℝ} (hp : 0 < η)
    (hm : ContinuousOn g (Ioi 0))
    (he : IntegrableOn (fun t => Real.exp (η*t)*(g t)^2) (Ioi 0)) :
    IntegrableOn g (Ioi 0) := by
  have dec := integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0
  refine (he.add dec).mono' (hm.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, Pi.add_apply, neg_mul, Real.exp_neg]
  have h := Real.exp_pos (η*t)
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_add,mul_inv_cancel₀ h.ne']
  nlinarith only [sq_nonneg (Real.exp (η*t)*|g t|-1), mul_nonneg h.le (abs_nonneg (g t)),
        congrArg (fun z => Real.exp (η*t)^2*z) (sq_abs (g t))]

structure EndDrift (w η : ℝ) where
  l : ℝ → ℝ
  err : ℝ → ℝ
  dl : ∀ t ∈ Ioi 0, HasDerivAt l (w+err t) t
  cont : ContinuousOn err (Ioi 0)
  energy : IntegrableOn (fun t => Real.exp (η*t)*(err t)^2) (Ioi 0)

theorem EndDrift.offset {w η : ℝ} (e : EndDrift w η) (hp : 0 < η) :
    ∃ b, Tendsto (fun t => e.l t-w*t) atTop (𝓝 b) := by
  have d : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun s => e.l s-w*s) (e.err t) t := by
    intro t ht
    apply ((e.dl t ht).sub ((hasDerivAt_id' t).const_mul w)).congr_deriv
    ring
  exact ⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi d
    (drift_integrable hp e.cont e.energy)⟩

def mirroredLength {w η : ℝ} (a b : EndDrift w η) (t : ℝ) :=
  2*fourthRoot (1+2*t)*(a.l (clock t)+b.l (clock t))

/-- The two initial lengths may differ. A weighted L² bound on each
velocity correction suffices for the exact coefficient after translation. -/
theorem two_end_growth {w η : ℝ} (a b : EndDrift w η) (hw : 0 < w)
    (hp : 0 < η) (s : ℝ) :
    Tendsto (fun t => mirroredLength a b (t+s)/(fourthRoot t*Real.log t)) atTop
      (𝓝 (2*w*fourthRoot 2)) ∧
    ∀ C : ℝ, ∀ᶠ t in atTop, C*fourthRoot t < mirroredLength a b (t+s) := by
  obtain ⟨x,hx⟩ := a.offset hp
  obtain ⟨y,hy⟩ := b.offset hp
  apply physical_growth s hw ((hx.add hy).div_const 2)
  filter_upwards with t
  unfold mirroredLength
  ring

end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.two_end_growth
