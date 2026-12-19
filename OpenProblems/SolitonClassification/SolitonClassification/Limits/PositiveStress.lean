import SolitonClassification.Limits.InflectionFloor

/-! # Stress bounded below forces a nondegenerate ellipse with a controlled axis ratio -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Ellipse.min_weight {Y W : ℝ → ℂ} (a : Ellipse Y W) :
    ∃ x, ‖W x‖=ratio Y^2 := by
  obtain ⟨x,h⟩ := a.2.2.2.2.2.1 (π/2)
  refine ⟨x,?_⟩
  rw [←radius_sq,a.weight,weight_sq,h,cos_pi_div_two,sin_pi_div_two]
  ring

theorem Convergence.positive_ellipse {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W)
    {δ : ℝ} (d : 0<δ) (h : ∀ n x, δ≤(p n).slow.w x) :
    Ellipse Y W ∧ δ≤ratio Y^2 := by
  have l (x : ℝ) : δ≤‖W x‖ := ge_of_tendsto (a.value x).norm
    (Eventually.of_forall fun n => h n x)
  rcases (Profile.full_trace a).ellipse_or_chain with e|k
  · obtain ⟨x,u⟩ := e.min_weight
    exact ⟨e,(l x).trans_eq u⟩
  have f := l (leftEnd W 0)
  rw [(k.endpoints k.center).2.2.1,norm_zero] at f
  exact (d.not_ge f).elim

theorem Profile.positive_rate (p : Profile) {δ : ℝ} (h : ∀ x, δ≤p.slow.w x) :
    √2/cycle*√δ*p.length≤p.arcFrequency 0 p.length := by
  have i := intervalIntegral.integral_mono_on (μ:=volume)
    p.length_pos.le (intervalIntegrable_const (c:=√δ)) (p.slow.w_c.sqrt.intervalIntegrable _ _)
    (fun x _ => Real.sqrt_le_sqrt (h x))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm] at i
  rw [p.frequency_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left i (div_nonneg (Real.sqrt_nonneg _) cycle_pos.le)

theorem period_bounded {p : ℕ → Profile} {δ b : ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (m : ∀ n x, δ≤(p n).slow.w x) (u : ∀ n, (p n).periodInflections≤b) :
    ∃ K, ∀ᶠ n in atTop, (p n).length≤K := by
  obtain ⟨C,c,g⟩ := arc_estimates
  let D := √2/cycle*√δ
  have j : 0<D := by have := cycle_pos;unfold D;positivity
  have v : Tendsto (fun n => C*mesh (p n).H) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mesh,neg_div,mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0<(1:ℝ)/3 by norm_num)).comp h).const_mul C
  refine ⟨(b+C)/(D/2),?_⟩
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    v.eventually_lt_const (by positivity : 0<D/2)] with n e k
  have i := (abs_le.mp (g _ e _ _ (p n).length_pos.le).crossing_count.2).1
  have a := (p n).positive_rate (m n)
  change D*_ ≤ _ at a
  rw [le_div_iff₀ (by positivity : 0<D/2)]
  have r := u n
  unfold Profile.periodInflections Profile.inflections Profile.normalizedCount at r
  linarith [mul_le_mul_of_nonneg_left ((div_le_one (p n).Hp).mpr e) c.le,
    mul_le_mul_of_nonneg_right k.le (p n).length_pos.le]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.positive_ellipse
#print axioms ClosedSimilarity.Limits.period_bounded
