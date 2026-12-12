import LengthGrowth.ActualFlow.ScaleLoad

/-! The exponentially decaying initial load fits an inverse-length budget.
The same large-length limit also controls the endpoint correction. -/

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem seed_exp {C ρ d : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hd : 0 < d) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, C * (R^n * Real.exp (-(1/d)*R)) ≤ ρ := by
  have h : Tendsto (fun R : ℝ => R/d) atTop atTop := tendsto_id.atTop_div_const hd
  have lim : Tendsto (fun R : ℝ => R^n * Real.exp (-(1/d)*R)) atTop (𝓝 0) := by
    have e := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h).const_mul (d^n)
    rw [mul_zero] at e
    refine e.congr fun R => ?_
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hd.ne',
      show -(1/d)*R = -(R/d) by ring]
  filter_upwards [lim.eventually (gt_mem_nhds (div_pos hρ hC))] with R hR
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (le_of_lt hR)

theorem seed_small {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) :
    ∀ᶠ R : ℝ in atTop, ∀ g : Forcing,
      ‖g‖^2 ≤ C * Real.exp (-(1/64)*R) → Real.sqrt R * ‖g‖ ≤ ρ / (2*R) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    seed_exp (show 0 < 4*C by positivity) (show 0 < ρ^2 by positivity)
      (show (0:ℝ) < 64 by norm_num) 3] with R hR he
  intro g hg
  apply (le_div_iff₀ (show 0 < 2*R by positivity)).mpr
  apply (sq_le_sq₀ (by positivity) hρ.le).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hR.le]
  calc
    _ = (4*R^3)*‖g‖^2 := by ring
    _ ≤ (4*R^3)*(C * Real.exp (-(1/64)*R)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 4*C*(R^3 * Real.exp (-(1/64)*R)) := by ring
    _ ≤ ρ^2 := he

theorem seed_length_small {C : ℝ} (hC : 0 < C) :
    ∀ᶠ R : ℝ in atTop, C * Real.exp (-(1/128)*R) ≤ 1/2 := by
  simpa only [pow_zero, one_mul] using seed_exp hC (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 128) 0

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.seed_small
#print axioms LengthGrowth.RotatingFront.Rows.Join.seed_length_small
