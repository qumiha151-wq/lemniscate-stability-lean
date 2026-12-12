import LengthGrowth.ActualFlow.ModeDom
import LengthGrowth.ActualFlow.ModeCut

/-! Removal of the spatial cutoff from the weak time identity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω₀ : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

open scoped ContDiff

theorem UnitFlow.mode_limit (h : UnitFlow R ω₀ l W Q)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (sφ : tsupport φ ⊆ Ioi 0) (hp : ContDiff ℝ ∞ ψ) (hh : ∀ z, |ψ z| ≤ 1) :
    (∫ t, deriv φ t * modePair (W t 0) ψ + φ t * modePair (Q t) ψ ∂half) = 0 := by
  have hd := (contDiff_one_iff_deriv.mp (contDiff_infty.mp hφ 1)).2
  have hi := modeDom (f := fun t => W t 0) (h.weak.field 0) (h.space 0) hd kφ.deriv
  have hj := modeDom h.weak.time h.time hφ.continuous kφ
  let F := fun (n : ℕ) t =>
    deriv φ t * modePair (W t 0) (modeCut n ψ) + φ t * modePair (Q t) (modeCut n ψ)
  have m (n : ℕ) : Measurable (F n) := by
    have hc := (modeCut_smooth n hp).continuous
    exact (hd.measurable.mul (modePair_meas (f := fun t => W t 0) (h.weak.field 0) hc)).add
      (hφ.continuous.measurable.mul (modePair_meas h.weak.time hc))
  have b (n : ℕ) (t : ℝ) : ‖F n t‖ ≤
      |deriv φ t| * endNorm 1 (W t 0) + |φ t| * endNorm 1 (Q t) := by
    have hc := (modeCut_smooth n hp).continuous
    unfold F
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (modePair_bound (h.value_mem t) hc (modeCut_unit n hh)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (modePair_bound (h.mode_mem t) hc (modeCut_unit n hh))
        (abs_nonneg _))
  have hl : Tendsto (fun n => ∫ t, F n t ∂half) atTop (𝓝
      (∫ t, deriv φ t * modePair (W t 0) ψ + φ t * modePair (Q t) ψ ∂half)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => (m n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall (b n)) (hi.add hj) ?_
    exact Eventually.of_forall fun t =>
      (tendsto_const_nhds.mul (modePair_lim (h.value_mem t) hp hh)).add
        (tendsto_const_nhds.mul (modePair_lim (h.mode_mem t) hp hh))
  apply tendsto_nhds_unique hl
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n =>
    (h.mode_test_inner hφ kφ sφ (modeCut_smooth n hp) (modeCut_support n ψ)).symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_limit
