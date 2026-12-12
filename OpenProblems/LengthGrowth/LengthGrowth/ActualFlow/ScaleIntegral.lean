import LengthGrowth.ActualFlow.ArcTruncate
import LengthGrowth.ActualFlow.GateCost

/-! Continuous primitives with a varying endpoint and weighted cost estimates
from an integrable majorant in time. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

theorem moving_integral {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z : ℝ × ℝ => ∫ x in (0:ℝ)..z.2, f z.1 x) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous hf

theorem moving_cost {F : ℝ → ℝ → ℝ} {R ω η D : ℝ}
    (hR : 1 ≤ R) (hw : 0 ≤ ω) (hf : Continuous (Function.uncurry F))
    {g : ℝ → ℝ} (hg : Integrable g half) (hi : (∫ t, g t ∂half) ≤ D)
    (hb : ∀ t, 0 ≤ t →
      (∫ x in (0:ℝ)..(R+ω*t), (Real.exp (η*t) * F t x)^2) ≤ g t) :
    Corrector.Cost F R ω η D := by
  let Q (t : ℝ) := ∫ x in (0:ℝ)..(R+ω*t), (Real.exp (η*t) * F t x)^2
  have he : Continuous (fun z : ℝ × ℝ => Real.exp (η * z.1)) := by fun_prop
  have hz : Continuous (fun t : ℝ => (t, R+ω*t)) := by fun_prop
  let G (t x : ℝ) := (Real.exp (η*t) * F t x)^2
  have hG : Continuous (Function.uncurry G) := by
    rw [show Function.uncurry G = fun z : ℝ × ℝ => (Real.exp (η*z.1) * Function.uncurry F z)^2 by
      funext z; cases z; rfl]
    exact (he.mul hf).pow 2
  have hc : Continuous Q := (moving_integral hG).comp hz
  have hq : Integrable Q half := by
    apply hg.mono' hc.aestronglyMeasurable
    filter_upwards [half_pos] with t ht
    have hn : 0 ≤ Q t := intervalIntegral.integral_nonneg
      (add_nonneg (zero_le_one.trans hR) (mul_nonneg hw ht.le)) fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact hb t ht.le
  refine ⟨hq, (integral_mono_ae hq hg ?_).trans hi⟩
  filter_upwards [half_pos] with t ht
  exact hb t ht.le

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.moving_integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.moving_cost
