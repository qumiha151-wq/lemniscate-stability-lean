import LengthGrowth.ActualFlow.JoinMult
import LengthGrowth.ActualFlow.JoinSplit

/-! Bounded operators for the partition of unity on a moving interval. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

structure Cuts (L : ℝ → ℝ) (a w : ℝ) where
  splitOp : Mult (fun t => split (L t)) 1
  win : Mult (fun t => cutoff (L t)) 1
  rateOp : Mult (fun t => rate (L t) w) (|w| * bound / a)
  derivOp : ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    Mult (fun t x => iteratedDeriv j (cutoff (L t)) x) (bound / a)

theorem cuts {L : ℝ → ℝ} {a : ℝ} (hc : Continuous L) (ha : 1 ≤ a)
    (hL : ∀ t, a ≤ L t) (w : ℝ) : Nonempty (Cuts L a w) := by
  have hp := zero_lt_one.trans_le ha
  have h (t : ℝ) : 1 ≤ L t := ha.trans (hL t)
  obtain ⟨s⟩ := mult (fun t => split (L t)) (split_cont hc h) zero_le_one (fun t x => by
    rw [abs_of_nonneg (split_nonneg _ _)]
    exact split_le_one _ _)
  obtain ⟨c⟩ := mult (fun t => cutoff (L t)) (cutoff_cont hc h) zero_le_one (fun t x => by
    rw [abs_of_nonneg (cutoff_nonneg _ _)]
    exact cutoff_le_one _ _)
  have hb := mul_nonneg (abs_nonneg w) bound_nonneg
  obtain ⟨r⟩ := mult (fun t => rate (L t) w) (rate_cont hc h w) (div_nonneg hb hp.le)
    (fun t x => (rate_bound (h t) w x).trans (div_le_div_of_nonneg_left hb hp (hL t)))
  refine ⟨s, c, r, fun j hj hk => Classical.choice ?_⟩
  exact mult (fun t x => iteratedDeriv j (cutoff (L t)) x) (cutoff_deriv_cont hc h j)
    (div_nonneg bound_nonneg hp.le)
    (fun t x => (cutoff_small (h t) x hj hk).trans
      (div_le_div_of_nonneg_left bound_nonneg hp (hL t)))

namespace Cuts
variable {L : ℝ → ℝ} {a w : ℝ} (d : Cuts L a w)

/-- The complement acts by the other partition weight, using the very
same splitting operator. -/
def complOp : Mult (fun t x => 1 - split (L t) x) 1 := by
  let T := ContinuousLinearMap.id ℂ Forcing - d.splitOp.T
  have he (g : Forcing) : ∀ᵐ t ∂half, ⇑(T g t) =ᵐ[half]
      fun x => ((1 - split (L t) x : ℝ) : ℂ) * g t x := by
    filter_upwards [Lp.coeFn_sub g (d.splitOp.T g), d.splitOp.formula g] with t ht hs
    change ⇑((g - d.splitOp.T g) t) =ᵐ[half] _
    rw [ht, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub (g t) (d.splitOp.T g t), hs] with x hx hx'
    rw [hx, Pi.sub_apply, hx', Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  refine ⟨T, T.opNorm_le_bound zero_le_one ?_, he, ?_⟩
  · intro g
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he g] with t ht
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (split_le_one _ _))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (split_nonneg _ _)) (norm_nonneg _)
  · intro g
    change Edge.realLoad (g - d.splitOp.T g) = Edge.realLoad g - d.splitOp.T (Edge.realLoad g)
    rw [map_sub, d.splitOp.real]

theorem compl_bound : ‖ContinuousLinearMap.id ℂ Forcing - d.splitOp.T‖ ≤ 1 :=
  d.complOp.bound

end Cuts
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.cuts
#print axioms LengthGrowth.RotatingFront.Rows.Join.Cuts.complOp
#print axioms LengthGrowth.RotatingFront.Rows.Join.Cuts.compl_bound

