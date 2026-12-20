import SolitonClassification.Ray.PhaseMass

/-! # Uniform normalized clock convergence, including the first zero of the limiting stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem Departure.height {z : ℕ → Motion} {Y W : ℝ → ℂ} (h : Departure z Y W)
    {t : ℝ} (i : t ∈ Icc 0 endTime) : ‖W t‖ = waveHeight t := by
  rw [(h.profile i).2,norm_mul,norm_neg,h.unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (height_nn i)]
namespace Run

variable {L q c : ℝ} {z : ℕ → Run L q c} {Y W : ℝ → ℂ}

theorem density_limit {s : ℕ → ℝ} {t b : ℝ} (r : Tendsto (fun n => (z n).R) atTop atTop)
    (h : Departure (fun n => (z n).motion) Y W) (k : b < endTime)
    (i : t ∈ Icc 0 b) (p : ∀ n, s n ∈ Icc 0 b) (l : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => (z n).motion.clock (s n)/(z n).R^6) atTop (𝓝 (density t)) := by
  obtain ⟨H,u⟩ := clear_long L q (c := c) k
  let a := fun n => √(2*(z n).motion.w (s n))/2
  have d : Tendsto (fun n => (n,s n)) atTop (focus t) := tendsto_id.prodMk l
  have b1 : Tendsto a atTop (𝓝 (density t)) := by
    have y := (h.conv.norm t).comp d
    rw [h.height ⟨i.1,i.2.trans k.le⟩] at y
    exact (y.const_mul 2).sqrt.div_const 2
  have b2 : Tendsto (fun n => (z n).motion.clock (s n)/(z n).R^6 - a n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp r).const_div_atTop
      ((2+b)/(2*threshold q)))
    filter_upwards [r.eventually (eventually_ge_atTop H)] with n g
    rw [Real.norm_eq_abs]
    exact (z n).clock_estimate (u _ g) (p n)
  simpa using b2.add b1

theorem clock_limit (L q c : ℝ) {b ε : ℝ} (k : b < endTime) (e : 0 < ε) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → ∀ t ∈ Icc 0 b,
      |x.motion.clock t/x.R^6 - density t| < ε := by
  apply uniform_on isCompact_Icc
  intro y r Y W h t i s j l
  have g := density_limit r h k i j l
  have v := (g.sub ((density_cont.tendsto t).comp l)).abs
  rw [sub_self,abs_zero] at v
  exact v.eventually (gt_mem_nhds e)

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.density_limit
#print axioms ClosedSimilarity.Limits.Ray.Run.clock_limit
