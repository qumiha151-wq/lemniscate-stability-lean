import Migration.Carrier.EnergyAsymptotic

/-! # Length requires only the first derivative estimate, energy uses two -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {Z : ℝ → ℂ} {X : ℕ → ℝ → ℂ}

def First (Z : ℝ → ℂ) (X : ℕ → ℝ → ℂ) (n : ℕ) (η : ℝ) := ∀ s ∈ cell,
  ‖deriv (X n) ((n:ℝ)*s) - Z s*T ((n:ℝ)*s)‖ ≤ η

def Second (Z : ℝ → ℂ) (X : ℕ → ℝ → ℂ) (n : ℕ) (η : ℝ) := ∀ s ∈ cell,
  ‖deriv (deriv (X n)) ((n:ℝ)*s) - Z s*((k ((n:ℝ)*s):ℂ)*N ((n:ℝ)*s))‖ ≤ η

theorem match_of_errors {η : ℕ → ℝ} (c : Continuous Z) (h : ∀ s, Z s ≠ 0)
    (d : ∀ᶠ n in atTop, ContDiff ℝ 2 (X n)) (a : Tendsto η atTop (𝓝 0))
    (b : ∀ᶠ n in atTop, First Z X n (η n) ∧ Second Z X n (η n)) :
    Match Z X := by
  refine ⟨c,h,d,fun ε e => ?_⟩
  filter_upwards [a.eventually (gt_mem_nhds e),b] with n u j s v
  rw [dist_comm,Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
  exact ⟨(j.1 s v).trans_lt u,(j.2 s v).trans_lt u⟩

theorem length_first {Y : ℝ → ℂ} {η : ℕ → ℝ} (c : Continuous (deriv Y))
    (d : ∀ᶠ n in atTop, ContDiff ℝ 1 (X n)) (a : Tendsto η atTop (𝓝 0))
    (b : ∀ᶠ n in atTop, First (deriv Y) X n (η n)) :
    Tendsto (fun n => length (normalize n (X n))) atTop (𝓝 (length Y / drift)) := by
  have h : Close (fun n s => ‖deriv (X n) ((n:ℝ)*s)‖) (fun _ s => ‖deriv Y s‖) := by
    intro ε e
    filter_upwards [a.eventually (gt_mem_nhds e),b] with n u j s v
    rw [dist_comm,Real.dist_eq,← velocity_norm (deriv Y) s ((n:ℝ)*s)]
    exact (abs_norm_sub_norm_le _ _).trans_lt ((j s v).trans_lt u)
  have k := h.integral
    (d.mono (fun _ z => ((z.continuous_deriv le_rfl).comp
      (continuous_const.mul continuous_id)).norm.continuousOn))
      (fun _ => c.norm) tendsto_const_nhds
  rw [div_eq_inv_mul]
  apply ((tendsto_const_nhds (x := drift⁻¹)).mul k).congr'
  filter_upwards [d,eventually_gt_atTop 0] with n v p
  exact (length_formula p (v.differentiable (by decide))).symm

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.match_of_errors
#print axioms MigrationGeometry.Carrier.Repeat.length_first
