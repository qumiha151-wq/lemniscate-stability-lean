import LengthGrowth.ActualFlow.ArcScalar
import LengthGrowth.ActualFlow.ArcVariation
import LengthGrowth.ActualFlow.ArcStart
import LengthGrowth.ActualFlow.ArcExpand

/-! Quadratic and difference estimates for the nonlinear position error,
with the perturbation measured only in L¹. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem phase_sub_integrable {R : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R)
    {x : ℝ} (hx : x ∈ uIcc 0 R) :
    phase R (f-g) x = phase R f x - phase R g x := by
  have sub : uIcc x R ⊆ uIcc 0 R := uIcc_subset_uIcc hx right_mem_uIcc
  exact intervalIntegral.integral_sub (hf.mono_set sub) (hg.mono_set sub)

theorem remainder_diff {R : ℝ} (hR : 1 ≤ R) {k f g : ℝ → ℝ} (hk : Continuous k)
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R) :
    |remainder R k f - remainder R k g| ≤
      R * (massNorm R f + massNorm R g) * massNorm R (f-g) := by
  have c := (phase_cont R hk).continuousOn (s := uIcc 0 R)
  have h₁ := (cosError_cont c (phase_continuous hf)).intervalIntegrable (μ := volume)
  have h₂ := (cosError_cont c (phase_continuous hg)).intervalIntegrable (μ := volume)
  have hp := zero_le_one.trans hR
  rw [remainder,remainder,← intervalIntegral.integral_sub h₁ h₂,← Real.norm_eq_abs]
  have cst : R * (massNorm R f + massNorm R g) * massNorm R (f-g) =
      ((massNorm R f + massNorm R g) * massNorm R (f-g)) * |R-0| := by
    rw [sub_zero,abs_of_nonneg hp]
    ring
  rw [cst]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hu := uIoc_subset_uIcc hx
  have hi : x ∈ Icc 0 R := (uIcc_of_le hp) ▸ hu
  have e : |phase R f x - phase R g x| ≤ massNorm R (f-g) := by
    rw [← phase_sub_integrable hf hg hu]
    exact phase_bound hR (hf.sub hg) hi
  rw [Real.norm_eq_abs]
  refine (cosError_diff _ _ _).trans ?_
  have h := add_le_add (phase_bound hR hf hi) (phase_bound hR hg hi)
  exact mul_le_mul h e (abs_nonneg _) ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h)

theorem remainder_sq {R : ℝ} (hR : 1 ≤ R) {k f : ℝ → ℝ} (hk : Continuous k)
    (hf : IntervalIntegrable f volume 0 R) :
    |remainder R k f| ≤ R * (massNorm R f)^2 := by
  have hz : IntervalIntegrable (0 : ℝ → ℝ) volume 0 R := intervalIntegrable_const
  simpa [remainder,phase,massNorm,cosError,sq,mul_assoc] using remainder_diff hR hk hf hz

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.remainder_diff
#print axioms LengthGrowth.RotatingFront.Rows.Join.remainder_sq
