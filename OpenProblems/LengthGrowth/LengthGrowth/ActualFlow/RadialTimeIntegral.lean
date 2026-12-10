import LengthGrowth.ActualFlow.RadialPathBudget
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace LengthGrowth.RadialWiener

theorem mode_time_integral {ι : Type*} [Countable ι] (w : ι → ℝ) (wp : ∀ i, 0 ≤ w i)
    (C : ι → ℝ → ℂ) {a b : ℝ} (ab : a ≤ b) (cc : ∀ i, ContinuousOn (C i) (Icc a b))
    (s : Summable (fun i => w i * ∫ t in a..b, ‖C i t‖)) :
    (∫ t in a..b, ∑' i,w i * ‖C i t‖) = ∑'i,w i * ∫ t in a..b, ‖C i t‖ := by
  let F := fun i t => w i * ‖C i t‖
  have ci (i) : IntervalIntegrable (F i) volume a b :=
    ((cc i).norm.intervalIntegrable_of_Icc ab).const_mul _
  have scope (i) : Integrable (F i) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (ci i)
  have eq (i) : (∫ t in Ioc a b, F i t) = w i * ∫ t in a..b, ‖C i t‖ := by
    rw [←intervalIntegral.integral_of_le ab,intervalIntegral.integral_const_mul]
  have ns (i) (t : ℝ) : ‖F i t‖ = F i t := Real.norm_of_nonneg (mul_nonneg (wp i) (norm_nonneg _))
  have sn : Summable (fun i => ∫ t in Ioc a b, ‖F i t‖) := by simpa only [ns,eq] using s
  have exchange := integral_tsum_of_summable_integral_norm scope sn
  rw [intervalIntegral.integral_of_le ab]
  simpa only [eq] using exchange.symm

/-- On any interval where the actual integrated forcing is absorbable, the
full Fourier series satisfies an integral inequality for its slope mass. -/
theorem slope_mass_budget {ι : Type*} [Countable ι] (freq : ι → ℝ) (C G : ι → ℝ → ℂ)
    {a b : ℝ} (ab : a ≤ b) (cc : ∀ i, ContinuousOn (C i) (Icc a b))
    (gc : ∀ i, ContinuousOn (G i) (Icc a b))
    (ode : ∀ i t, t ∈ Ioo a b → HasDerivAt (C i) (G i t - symbol (freq i) • C i t) t)
    (ini : Summable (fun i => weight (freq i)*‖C i a‖))
    (fs : Summable (fun i => weight (freq i) * ∫ t in a..b, ‖G i t‖))
    (absorb : (∑'i,weight (freq i) * ∫ t in a..b, ‖G i t‖) ≤
      (∑'i,weight (freq i)^5 * ∫ t in a..b, ‖C i t‖)/512) :
    (∑'i,weight (freq i)*‖C i b‖) + (∫ t in a..b, ∑'i,weight (freq i)*‖C i t‖)/512 ≤
      ∑'i,weight (freq i)*‖C i a‖ := by
  obtain ⟨_,hs,budget⟩ := wiener_path_budget freq C G ab cc gc ode ini fs
  let w := fun i => weight (freq i)
  have w1 (i) : 1 ≤ w i := by dsimp [w,weight]; linarith [abs_nonneg (freq i)]
  have wp (i) : 0 ≤ w i := le_trans zero_le_one (w1 i)
  have bound (i) : w i * (∫ t in a..b, ‖C i t‖) ≤ w i^5 * (∫ t in a..b, ‖C i t‖) := by
    apply mul_le_mul_of_nonneg_right _ (intervalIntegral.integral_nonneg ab (fun _ _ => norm_nonneg _))
    exact le_self_pow₀ (w1 i) (by decide)
  have ls : Summable (fun i => w i * ∫ t in a..b, ‖C i t‖) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (wp i) (intervalIntegral.integral_nonneg ab
      (fun _ _ => norm_nonneg _))) bound hs
  rw [mode_time_integral (fun i => weight (freq i)) wp C ab cc ls]
  have le := ls.tsum_le_tsum bound hs
  dsimp only [w] at le
  linarith

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.slope_mass_budget
