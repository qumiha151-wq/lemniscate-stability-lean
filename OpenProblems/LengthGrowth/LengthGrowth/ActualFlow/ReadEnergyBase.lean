import LengthGrowth.ActualFlow.ReadBound
import LengthGrowth.ActualFlow.ReadJet

/-! Weighted spatial readings on the moving interval. A representative of a
space-time L² field may be restricted at almost every time without increasing
its integral norm. -/

noncomputable section
open MeasureTheory Filter Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

def WeightedRead (R ω η : ℝ) (u : ℝ → ℝ → ℝ) (F : Forcing) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R ω t), Real.exp (η*t) * u t x = (F t x).re

namespace WeightedRead

variable {R ω η : ℝ} {u v : ℝ → ℝ → ℝ} {F G : Forcing}

private theorem sub_measure (s : ℝ) : endMeasure s ≤ half :=
  Measure.restrict_mono (show Ioc 0 s ⊆ Ioi 0 from fun _ h => h.1) le_rfl

theorem of_mode {q : ℝ → ℝ → ℝ}
    (hr : Reads G (fun t x => ((Real.exp (η*t)*q t x : ℝ) : ℂ)))
    (he : ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R ω t),
      F t x + ((Real.exp (η*t)*q t x : ℝ) : ℂ) = ((Real.exp (η*t)*u t x : ℝ) : ℂ)) :
    WeightedRead R ω η u (F+G) := by
  filter_upwards [hr, he, Lp.coeFn_add F G] with t ht hz ha
  filter_upwards [hz, ae_mono (sub_measure _) ht,
    ae_mono (sub_measure _) (Lp.coeFn_add (F t) (G t))] with x hx hr' hs
  rw [ha, Pi.add_apply, hs, Pi.add_apply, hr', hx, Complex.ofReal_re]

theorem sub (h : WeightedRead R ω η u F) (k : WeightedRead R ω η v G) :
    WeightedRead R ω η (u-v) (F-G) := by
  filter_upwards [h, k, Lp.coeFn_sub F G] with t ht hz ha
  filter_upwards [ht, hz, ae_mono (sub_measure _) (Lp.coeFn_sub (F t) (G t))] with x hx hy hs
  rw [Pi.sub_apply, Pi.sub_apply, mul_sub, hx, hy, ha, Pi.sub_apply, hs, Pi.sub_apply,
    Complex.sub_re]

theorem mem (h : WeightedRead R ω η u F) :
    ∀ᵐ t ∂half, MemLp (u t) 2 (endMeasure (lengthAt R ω t)) := by
  filter_upwards [h] with t ht
  have hm := read_memLp (F t) (u := fun x => Real.exp (η*t) * u t x) ht
  have he : (fun x => (Real.exp (η*t))⁻¹ * (Real.exp (η*t) * u t x)) = u t := by
    funext x
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  exact he ▸ hm.const_mul (Real.exp (η*t))⁻¹

theorem energy (h : WeightedRead R ω η u F) (hm : Measurable (Function.uncurry u)) :
    Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R ω t) (u t))^2) half ∧
    (∫ t, (Real.exp (η*t) * endNorm (lengthAt R ω t) (u t))^2 ∂half) ≤ ‖F‖^2 := by
  have he : Measurable (fun t : ℝ => Real.exp (η*t)) := by fun_prop
  have hc := (he.mul (endNorm_meas (length_cont R ω).measurable hm)).pow_const 2
  have hi : Integrable (fun t => ‖F t‖^2) half :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp F).1).mp (Lp.memLp F)
  have hb : ∀ᵐ t ∂half, (Real.exp (η*t) * endNorm (lengthAt R ω t) (u t))^2 ≤ ‖F t‖^2 := by
    filter_upwards [h] with t ht
    have hq := read_norm (F t) (u := fun x => Real.exp (η*t) * u t x) ht
    rw [read_scale _ (Real.exp_pos _).le] at hq
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (endNorm_nonneg _ _)) hq 2
  have hq : Integrable (fun t => (Real.exp (η*t)*endNorm (lengthAt R ω t) (u t))^2) half := by
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards [hb] with t ht
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hq, (integral_mono_ae hq hi hb).trans_eq ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)

end WeightedRead
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.WeightedRead.of_mode
#print axioms LengthGrowth.RotatingFront.Rows.Join.WeightedRead.sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.WeightedRead.mem
#print axioms LengthGrowth.RotatingFront.Rows.Join.WeightedRead.energy
