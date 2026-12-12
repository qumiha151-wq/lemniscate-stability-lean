import LengthGrowth.ActualFlow.ArcStart
import LengthGrowth.ActualFlow.ArcExpand

/-! The reference curvature is cut to one before the region used by
the smooth columns. The L¹ discrepancy is exponentially small. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

def truncated (a : Profile) (R x : ℝ) : ℝ := 1 + core R x * (a.k x - 1)

private theorem kc (a : Profile) : Continuous a.k :=
  continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt

theorem truncated_cont (a : Profile) (R : ℝ) : Continuous (truncated a R) := by
  have hc : Continuous (core R) := (cutoff_smooth R).continuous.comp
    (continuous_const.mul continuous_id)
  exact continuous_const.add (hc.mul ((kc a).sub continuous_const))

theorem truncated_flat (a : Profile) {R : ℝ} (hR : 1 ≤ R) :
    ∀ x ∈ Icc (R/2) R, truncated a R x = 1 := by
  intro x hx
  rw [truncated, core_zero hR (show R/5 ≤ x by linarith [hx.1]), zero_mul, add_zero]

theorem front_integrable {a : Profile} (h : Matching.Front a) :
    IntegrableOn (fun x => |a.k x - 1|) (Ioi (0:ℝ)) := by
  obtain ⟨C, he⟩ := h.exponential_jet 0
  have hi : Integrable (fun x => C * Real.exp (-(1/8)*x)) half :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul C
  apply hi.mono' ((kc a).sub continuous_const).abs.aestronglyMeasurable
  filter_upwards [half_pos] with x hx
  rw [Real.norm_eq_abs, abs_abs]
  have h' := he x hx.le
  rw [Finset.range_zero, Finset.sum_empty, add_zero] at h'
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans h'

theorem truncation_bound {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R → (∫ x in (0:ℝ)..R, |truncated a R x - 1|) ≤ M := by
  have hi := front_integrable h
  refine ⟨∫ x in Ioi (0:ℝ), |a.k x - 1|, integral_nonneg (fun _ => abs_nonneg _), ?_⟩
  intro R hR
  have hu : Continuous (fun x => |truncated a R x - 1|) :=
    ((truncated_cont a R).sub continuous_const).abs
  have hv : Continuous (fun x => |a.k x - 1|) := ((kc a).sub continuous_const).abs
  refine (intervalIntegral.integral_mono_on (zero_le_one.trans hR)
    (hu.intervalIntegrable 0 R) (hv.intervalIntegrable 0 R) ?_).trans ?_
  · intro x _
    rw [truncated, add_sub_cancel_left, abs_mul, abs_of_nonneg (core_nonneg _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (core_le_one _ _)
  · rw [intervalIntegral.integral_of_le (zero_le_one.trans hR)]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (Filter.Eventually.of_forall fun _ hx => hx.1)

theorem truncation_point {a : Profile} (h : Matching.Front a) {R : ℝ}
    (hR : 896 ≤ R) (x : ℝ) :
    |truncated a R x - a.k x| ≤ (2/10^10) * Real.exp (-(R/8-112)/8) := by
  rcases le_total x (R/8) with hx | hx
  · rw [truncated, core_one (by linarith) hx, one_mul, add_sub_cancel, sub_self, abs_zero]
    positivity
  have he : |a.k x - 1| ≤ (2/10^10) * Real.exp (-(x-112)/8) :=
    (Tail.coord4 _ 0).trans (h.decay x (by linarith))
  rw [show truncated a R x - a.k x = -(1 - core R x) * (a.k x - 1) by
    unfold truncated
    ring, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr (core_le_one _ _))]
  refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (core_nonneg _ _))).trans
    (he.trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem truncation_difference {a : Profile} (h : Matching.Front a) {R : ℝ} (hR : 896 ≤ R) :
    massNorm R (truncated a R - a.k) ≤ R * ((2/10^10) * Real.exp (-(R/8-112)/8)) := by
  have hc := ((truncated_cont a R).sub (kc a)).abs
  have hi : IntervalIntegrable (fun _ => (2/10^10) * Real.exp (-(R/8-112)/8)) volume 0 R :=
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
    hi (fun x _ => truncation_point h hR x)).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_flat
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncation_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncation_difference

