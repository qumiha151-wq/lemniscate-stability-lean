import SolitonClassification.Limits.ArcEstimates
import SolitonClassification.Limits.PeriodicMoments

/-! # Passage to arbitrary moving endpoints, including collapsing intervals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem affine_average (f : ℝ → ℝ) (s t : ℝ) :
    (∫ x in s..t, f x) = (t-s)*(∫ v in (0:ℝ)..1, f ((t-s)*v+s)) := by
  by_cases h : t-s=0
  · rw [h,zero_mul,sub_eq_zero.mp h,intervalIntegral.integral_same]
  rw [intervalIntegral.integral_comp_mul_add f h s,smul_eq_mul,mul_zero,
      zero_add,mul_one,sub_add_cancel,mul_inv_cancel_left₀ h]

theorem moving_integral {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {u v : ℕ → ℝ}
    {s t B : ℝ} (i : Tendsto u atTop (𝓝 s)) (j : Tendsto v atTop (𝓝 t))
    (c : ∀ n, Continuous (f n)) (k : ∀ n x, ‖f n x‖≤B)
    (h : ∀ x, Tendsto (fun p => f p.1 p.2) (focus x) (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in u n..v n, f n x) atTop (𝓝 (∫ x in s..t, g x)) := by
  let F (n : ℕ) (y : ℝ) := f n ((v n-u n)*y+u n)
  let G (y : ℝ) := g ((t-s)*y+s)
  have m : Tendsto (fun n => ∫ y in (0:ℝ)..1,F n y) atTop
      (𝓝 (∫ y in (0:ℝ)..1,G y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => B) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n =>
        ((c n).comp (by fun_prop : Continuous (fun y : ℝ => (v n-u n)*y+u n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun y _ => k n _
    exact Eventually.of_forall fun y _ =>
      (h _).comp (tendsto_id.prodMk (((j.sub i).mul_const y).add i))
  rw [affine_average g]
  exact ((j.sub i).mul m).congr fun n => (affine_average (f n) (u n) (v n)).symm

theorem tendsto_of_vanishing_error {f g b : ℕ → ℝ} {x : ℝ}
    (l : Tendsto g atTop (𝓝 x)) (v : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n-g n|≤b n) : Tendsto f atTop (𝓝 x) := by
  have i : Tendsto (fun n => f n-g n) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq,sub_zero] using
      squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg (f n-g n))) h v
  simpa only [sub_add_cancel,zero_add] using i.add l

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.moving_integral
#print axioms ClosedSimilarity.Limits.tendsto_of_vanishing_error
