import Migration.QuarterDerivativeWeight
import Migration.QuarterCoordinates

/-! Compare slices with different time domains in the encoded norm.
Lifting both data by the heat operator preserves their initial traces. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Quarter
open _root_.MigrationGeometry.RestartDuhamel.Field PrimitiveBounds
set_option maxHeartbeats 700000

theorem field_bound {h : ℝ} (x : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    ‖field x t s‖ ≤ ‖x‖ := by
  rw [field,←abs_total x]
  exact (norm_tsum_le_tsum_norm (term_summable x t s)).trans
    ((term_summable x t s).tsum_le_tsum (term_le x t s) (abs_summable x))

variable {a b : ℝ} (x : Spectrum a) (y : Spectrum b)
  (u : Icc (0:ℝ) a) (t : Icc (0:ℝ) b)

private theorem gap_by_trace (z : Spectrum 1) (s : ℝ)
    (same : ∀ n, x n u-y n t = z n (startTime one_pos)) :
    ‖field x u s-field y t s‖ ≤ ‖z‖ := by
  have e : field x u s-field y t s=field z (startTime one_pos) s := by
    unfold field
    rw [←(term_summable x u s).of_norm.tsum_sub (term_summable y t s).of_norm]
    apply tsum_congr
    intro n
    rw [term,term,term,←sub_mul,same]
  rw [e]
  exact field_bound _ _ _

private def liftedGap : Spectrum 1 := heat 1 (slice x u)-heat 1 (slice y t)

private theorem liftedGap_zero (n : ℤ) :
    liftedGap x y u t n (startTime one_pos) = x n u-y n t := by
  change (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*x n u -
    (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*y n t = _
  simp

theorem trace_jet_gaps {K : ℝ} (hk : 1≤K) (s : ℝ) :
    let e := ‖encode hk (slice x u-slice y t)‖
    ‖AngularReality.reconstructedAngle x u s-AngularReality.reconstructedAngle y t s‖ ≤ e ∧
    ‖field (tangentRate x) u s-field (tangentRate y) t s‖ ≤ K*e ∧
    ‖field (secondRate x) u s-field (secondRate y) t s‖ ≤ K^2*e := by
  have g : ‖encode hk (liftedGap x y u t)‖ ≤ ‖encode hk (slice x u-slice y t)‖ :=
    heat_error hk _ _
  refine ⟨?_,?_,?_⟩
  · rw [←angle_field,←angle_field]
    apply le_trans _ ((angle_gain hk _).trans g)
    apply gap_by_trace
    intro n
    change plainSymbol n * x n u-plainSymbol n * y n t=
      plainSymbol n*liftedGap x y u t n (startTime one_pos)
    rw [liftedGap_zero,mul_sub]
  · apply le_trans _ ((tangent_gain hk _).trans (mul_le_mul_of_nonneg_left g (by positivity)))
    apply gap_by_trace
    intro n
    change firstSymbol n * x n u-firstSymbol n * y n t=
      firstSymbol n*liftedGap x y u t n (startTime one_pos)
    rw [liftedGap_zero,mul_sub]
  · apply le_trans _ ((second_gain hk _).trans (mul_le_mul_of_nonneg_left g (sq_nonneg _)))
    apply gap_by_trace
    intro n
    change secondSymbol n * x n u-secondSymbol n * y n t=
      secondSymbol n*liftedGap x y u t n (startTime one_pos)
    rw [liftedGap_zero,mul_sub]

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.trace_jet_gaps
