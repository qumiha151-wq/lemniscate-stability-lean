import LengthGrowth.ActualFlow.GapFormula

/-! A pointwise bound for a second order operator plus a Volterra
integral. No differentiation under the integral is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open Real

def lowerSize (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  |iteratedDeriv 2 v x| + |deriv v x| + |v x| + ∫ y in (0:ℝ)..x, |v y|

theorem lower_size_nonneg (v : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lowerSize v x :=
  by
    unfold lowerSize
    exact add_nonneg (by positivity) (intervalIntegral.integral_nonneg hx fun _ _ => abs_nonneg _)

theorem lower_diff {x : ℝ} (hx : 0 ≤ x) {J K v : ℝ → ℝ}
    (hJ : Continuous J) (hK : Continuous K) (hv : Continuous v)
    {d e : ℕ → ℝ} {A : ℝ}
    (hl : ∀ i : ℕ, i ≤ 2 → |d i - e i| ≤ A)
    (hk : ∀ y ∈ Icc 0 x, |J y - K y| ≤ A) :
    |lowerAction d J v x - lowerAction e K v x| ≤ A * lowerSize v x := by
  have hi : IntervalIntegrable (fun r => J r * v r) volume 0 x :=
    (hJ.mul hv).intervalIntegrable 0 x
  have hj : IntervalIntegrable (fun r => K r * v r) volume 0 x :=
    (hK.mul hv).intervalIntegrable 0 x
  have h :
      |(∫ r in (0:ℝ)..x, J r * v r) - (∫ r in (0:ℝ)..x, K r * v r)| ≤
        A * ∫ r in (0:ℝ)..x, |v r| := by
    rw [← intervalIntegral.integral_sub hi hj, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
      (intervalIntegral.integral_mono_on hx (hi.sub hj).abs
        ((hv.abs.intervalIntegrable 0 x).const_mul A) ?_)
    intro y hy
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hk y hy) (abs_nonneg _)
  have hs (i : ℕ) (hi : i ≤ 2) (r : ℝ) : |d i*r - e i*r| ≤ A * |r| := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hl i hi) (abs_nonneg _)
  unfold lowerAction lowerSize
  rw [add_sub_add_comm,add_sub_add_comm (d 2 * _ + _),add_sub_add_comm (d 2 * _)]
  simp only [mul_add]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hs _ le_rfl _) (hs 1 (by decide) _)))
      (hs 0 (by decide) _))) h)

theorem smoothKernel_cont (a : Profile) (x : ℝ) : Continuous (smoothKernel a x) := by
  have hk := a.smooth.1.continuous
  have hf := a.smooth.2.2.1.continuous
  unfold smoothKernel
  rw [a.k_second]
  fun_prop

theorem dilatedKernel_cont (a : Profile) (L b x : ℝ) :
    Continuous (dilatedKernel a L b x) :=
  continuous_const.mul ((smoothKernel_cont a _).comp (continuous_const.mul continuous_id))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.lower_diff
