import CentroidEscape.ShortWindow
import CentroidEscape.MetricMidpointFlow

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open MetricStability

theorem midpoint_seed (p q : Three) :
    shootingInitial ((1/2:ℝ) • (p+q))=(1/2:ℝ) • (shootingInitial p+shootingInitial q) := by
  ext i
  fin_cases i <;> simp [shootingInitial] <;> ring

theorem midpoint_in {p q : Three} (hp : p ∈ window) (hq : q ∈ window) :
    (1/2:ℝ) • (p+q) ∈ window := by
  simpa only [smul_add,window] using (convex_closedBall seed (2*δ)) hp hq
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)

theorem project_avg (x y z : WeightedState) :
    shootingProjection ((1/2:ℝ) • (x+y)-z) =
      (1/2:ℝ) • (shootingProjection x+shootingProjection y)-shootingProjection z := by
  ext i
  fin_cases i <;> simp [shootingProjection] <;> ring

/-- A midpoint estimate at fixed physical length. -/
theorem fixed_mid {p q : Three} (hp : p ∈ window) (hq : q ∈ window)
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    ‖G ((1/2:ℝ) • (p+q)) t - (1/2:ℝ) • (G p t + G q t)‖ ≤ 21*10^12 * ‖p-q‖^2 := by
  let m := (1/2:ℝ) • (p+q)
  have a := shootingFlow_metric_midpoint U u_pos.le (shootingInitial p) (shootingInitial q)
    (tracked hp) (tracked hq) (by rw [← midpoint_seed]; exact tracked (midpoint_in hp hq)) t ht
  rw [← midpoint_seed] at a
  have e := exponential (ht.2.trans u_max)
  have b : exp (2*(39/20)*t) ≤ 4000000^2 := by
    rw [mul_assoc,two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ (exp_pos _).le e.le 2
  have i := pow_le_pow_left₀ (metricNorm_nonneg _) (shootingInitial_metric_bound p q) 2
  have v := mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 5/26)) i
    (sq_nonneg _) (by positivity)
  let y := (1/2:ℝ) • (trace p t+trace q t)-trace m t
  have w : metricNorm y ≤ 5/26 * 4000000^2 * ((13/8)*‖p-q‖)^2 := a.trans v
  have k := shootingProjection_metric_bound y
  rw [norm_sub_rev]
  unfold G
  rw [← project_avg]
  exact k.trans ((mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ)≤5/2)).trans
    (by nlinarith only [sq_nonneg ‖p-q‖]))

theorem F_cont : ContinuousOn F window := by
  have k : LipschitzOnWith 500000000 F window := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    have v := time_lip p (time_in hp) (time_in hq)
    have a := state_lip hp hq (time_in hq)
    have w := shootingProjection_lipschitz.norm_sub_le (trace p (p 2)) (trace q (q 2))
    have r := norm_sub_le_norm_sub_add_norm_sub (trace p (p 2)) (trace p (q 2)) (trace q (q 2))
    rw [dist_eq_norm,dist_eq_norm]
    norm_num only [NNReal.coe_ofNat] at w ⊢
    refine w.trans ?_
    linarith only [v,a,r,param_lip (p:=p) (q:=q),norm_nonneg (p-q)]
  exact k.continuousOn

end CentroidEscape.Short
#print axioms CentroidEscape.Short.fixed_mid
#print axioms CentroidEscape.Short.F_cont
