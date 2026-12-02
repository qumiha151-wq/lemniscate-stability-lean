import Migration.HeightCapPerturbation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Support transfer from a bound on the speed of the terminal curves
obtained by restarting at intermediate times on an approximate path. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.PathResidual

theorem strict_of_integrated_residual {ι : Type*} (early : ι → ℂ)
    (terminal velocity : ι → ℝ → ℂ) (bound : ℝ → ℝ) {T H low : ℝ} (time : 0 ≤ T)
    (cont : ∀ u, ContinuousOn (terminal u) (Icc 0 T))
    (diff : ∀ u r, r ∈ Ioo 0 T → HasDerivAt (terminal u) (velocity u r) r)
    (speed : ∀ u, ∀ᵐ r, r ∈ Ioc 0 T → ‖velocity u r‖ ≤ bound r)
    (velocity_integrable : ∀ u, IntervalIntegrable (velocity u) volume 0 T)
    (integrable : IntervalIntegrable bound volume 0 T)
    (initial : ∀ u, (early u).im ≤ H)
    (approx : ∀ u, low ≤ (terminal u T).im)
    (gap : (∫ r in (0:ℝ)..T, bound r) < low-H) :
    ∃ line : ℝ, (∀ u, (early u).im < line) ∧ (∀ u, line < (terminal u 0).im) := by
  let budget := ∫ r in (0:ℝ)..T, bound r
  change budget < low-H at gap
  refine ⟨(H+low-budget)/2, ?_, ?_⟩
  · intro u
    linarith [initial u]
  · intro u
    have ft := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (f:=terminal u) (f':=velocity u) (a:=0) (b:=T)
      (by simpa [uIcc_of_le time] using cont u)
      (by simpa [min_eq_left time,max_eq_right time] using fun r hr =>
            (diff u r hr).hasDerivWithinAt (s:=Ioi r))
      (velocity_integrable u)
    have h : ‖terminal u T-terminal u 0‖ ≤ budget := by
      rw [← ft]
      exact intervalIntegral.norm_integral_le_of_norm_le time (speed u) integrable
    have c := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)
    rw [Complex.sub_im] at c
    linarith [approx u]

#print axioms strict_of_integrated_residual
end MigrationGeometry.PathResidual

