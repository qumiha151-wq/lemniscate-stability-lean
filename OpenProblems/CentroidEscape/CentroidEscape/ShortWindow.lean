import CentroidEscape.ShortTerminal
import CentroidEscape.MetricShootingMaps

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open MetricStability

theorem metricPair (T : ℝ) (hT : 0≤T)
    {a b : WeightedState}
    (ha : ∀t∈Icc 0 T, shootingFlow T hT t a∈weightedTube)
    (hb : ∀t∈Icc 0 T, shootingFlow T hT t b∈weightedTube) :
    ∀t∈Icc 0 T, metricNorm (shootingFlow T hT t a-shootingFlow T hT t b)≤
      metricNorm (a-b)*exp ((39/20)*t) := by
  have hh := metric_exact_trajectories hT
    (fun t ht=>(shootingFlow_derivative T hT a ht).continuousAt.continuousWithinAt)
    (fun t ht=>(shootingFlow_derivative T hT b ht).continuousAt.continuousWithinAt)
    (fun t ht=>by
      have hd := shootingFlow_derivative T hT a (Ico_subset_Icc_self ht)
      simpa only [clippedField_eq (ha t (Ico_subset_Icc_self ht))] using hd.hasDerivWithinAt)
    (fun t ht=>by
      have hd := shootingFlow_derivative T hT b (Ico_subset_Icc_self ht)
      simpa only [clippedField_eq (hb t (Ico_subset_Icc_self ht))] using hd.hasDerivWithinAt)
    (fun t ht=>ha t (Ico_subset_Icc_self ht)) (fun t ht=>hb t (Ico_subset_Icc_self ht))
  simpa only [shootingFlow_zero,sub_zero] using hh

theorem exponential {T : ℝ} (hT : T≤15/2) :
    Real.exp ((39/20)*T)<4000000 := by
  have happrox := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  have hone : Real.exp 1≤(11/4:ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at happrox
    linarith
  calc
    Real.exp ((39/20)*T) ≤ Real.exp 15 := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1)^15 := by simp
    _ ≤ (11/4:ℝ)^15 := pow_le_pow_left₀ (Real.exp_pos _).le hone 15
    _ < 4000000 := by norm_num


def window := Metric.closedBall seed (2*δ)
theorem delta_pos : 0 < δ := by norm_num [δ]
theorem seed_in : seed ∈ window := Metric.mem_closedBall_self (by linarith only [delta_pos])

theorem time_in {p : Three} (h : p ∈ window) : p 2 ∈ Icc 0 U := by
  have k : ‖p-seed‖≤2*δ := by rwa [← dist_eq_norm]
  have v := (norm_le_pi_norm _ (2:Fin 3)).trans k
  rw [Real.norm_eq_abs,Pi.sub_apply,time_param,abs_le] at v
  unfold δ at v
  rw [U]
  exact ⟨by linarith only [v.1,t_min],by linarith only [v.2]⟩

theorem tracked {p : Three} (h : p ∈ window) :
    ∀ t ∈ Icc 0 U, trace p t ∈ weightedTube := by
  have k : ‖p-seed‖≤2*δ := by rwa [← dist_eq_norm]
  have a := shootingInitial_metric_bound p seed
  have b := exponential u_max
  apply (shootingFlow_metric_neighborhood U u_pos.le inside (b:=shootingInitial p) ?_).1
  have r := mul_le_mul a b.le (exp_pos _).le (by positivity)
  exact r.trans_lt (by unfold δ at k;linarith)

theorem state_lip {p q : Three} (a : p ∈ window) (b : q ∈ window)
    {t : ℝ} (ht : t ∈ Icc 0 U) : ‖trace p t-trace q t‖ ≤ 6500000 * ‖p-q‖ := by
  have p1 := shootingInitial_metric_bound p q
  have p2 := exponential (ht.2.trans u_max)
  have e := metricPair U u_pos.le (tracked a) (tracked b) t ht
  have f := mul_le_mul p1 p2.le (exp_pos _).le (by positivity)
  exact (weightedNorm_le_metricNorm _).trans (e.trans (f.trans_eq (by ring)))

theorem time_lip (p : Three) {s t : ℝ} (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) :
    ‖trace p s-trace p t‖ ≤ 2 * |s-t| := by
  have a := (shootingFlow_time_lipschitz U u_pos.le (shootingInitial p)).dist_le_mul s hs t ht
  rw [trace,trace]
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_ofNat] at a
  exact a

theorem param_lip {p q : Three} :
    |p 2-q 2| ≤ ‖p-q‖ := by
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (p-q) (2:Fin 3)

theorem from_seed (p : Three) (hp : p ∈ window) :
    ‖trace p (p 2) - trace seed T‖ ≤ 7000000*‖p-seed‖ := by
  have a := state_lip hp seed_in (time_in hp)
  have b := time_lip seed (time_in hp) (time_in seed_in)
  have e := param_lip (p:=p) (q:=seed)
  rw [time_param] at b e
  have t := norm_sub_le_norm_sub_add_norm_sub (trace p (p 2)) (trace seed (p 2)) (trace seed T)
  linarith only [a,b,e,t,norm_nonneg (p-seed)]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.tracked
#print axioms CentroidEscape.Short.state_lip
#print axioms CentroidEscape.Short.from_seed
